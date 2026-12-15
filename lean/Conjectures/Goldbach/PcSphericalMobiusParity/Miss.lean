import Conjectures.Goldbach.PcSphericalMobiusParity.Tilt
import Conjectures.Goldbach.PcSphericalMobiusParity.Orient

open Finset Real CarryGap
noncomputable section
namespace SpherePC

def rareRate (b : ℕ) := tiny b / 800000
def missRate (b : ℕ) := tiny b * rareRate b

def loss (b h : ℕ) (C p : ℝ) :=
  C^2 * exp (-missRate b * (p*h)) + (scale b * h)^2 * exp (-rareRate b * h)

theorem rare_pos {b} (hb : 100 ≤ b) : 0 < rareRate b :=
  div_pos (tiny_pos hb) (by norm_num)

theorem miss_pos {b} (hb : 100 ≤ b) : 0 < missRate b :=
  mul_pos (tiny_pos hb) (rare_pos hb)

namespace Cfg

variable {h : ℕ} {a : Cfg h} {C : ℝ} {W : ℕ → ℝ}

theorem both_point (σ) (hw : Supply a.b h C W) {z} (hz : z ∈ grid a.mdl.states) :
    a.both σ W z ≤ (scale a.b * h)^2 := by
  rw [both,sq]
  exact mul_le_mul (hw.point _ (a.num_lt σ (fun i => (a.pair_lt hz i).1)))
    (hw.point _ (a.num_lt σ (fun i => (a.pair_lt hz i).2))) (hw.nn _)
    (mul_nonneg (zero_le_one.trans (scale_ge a.hb)) (Nat.cast_nonneg _))

theorem split_hits (σ) (hw : Supply a.b h C W) (A)
    {z} (hz : z ∈ grid a.mdl.states) :
    exp (-(tiny a.b * a.p) * a.hits A z) * a.both σ W z ≤
      exp (-(tiny a.b * a.p) * (tiny a.b / 4 * A.card)) * a.both σ W z +
      ((scale a.b * h)^2 * exp (tiny a.b / 4 * A.card)) * exp (-a.hits A z) := by
  have hn : 0 ≤ a.both σ W z := mul_nonneg (hw.nn _) (hw.nn _)
  rcases le_total (tiny a.b / 4 * A.card) (a.hits A z) with h1|h1
  · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h1
        (neg_nonpos.mpr (mul_nonneg (tiny_pos a.hb).le a.hp.le)))) hn) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have hg : 0 ≤ a.hits A z := sum_nonneg fun _ _ => by unfold bit; split <;> norm_num
    have he : exp (-(tiny a.b*a.p)*a.hits A z) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (tiny_pos a.hb).le a.hp.le)) hg)
    rw [mul_assoc,← exp_add]
    exact (mul_le_of_le_one_left hn he).trans ((both_point σ hw hz).trans
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_exp_iff.mpr (by linarith))))

theorem miss_avg (σ) (hw : Supply a.b h C W) {A} (ha : A ⊆ a.J) :
    a.mdl.joint (fun r w => a.miss A r w * a.endpoint σ W r w) ≤
      exp (-(tiny a.b * a.p) * (tiny a.b / 4 * A.card)) * C^2 +
      ((scale a.b * h)^2 * exp (tiny a.b / 4 * A.card)) * exp (-(tiny a.b)/2 * A.card) := by
  let g := a.both σ W
  let f := fun r z => a.miss A r (a.mdl.flip r z) * g z
  have e : a.mdl.joint (fun r w => a.miss A r w * a.endpoint σ W r w) = a.mdl.joint f := by
    rw [a.mdl.joint_turn univ]
    refine sum_congr rfl fun r _ => congrArg (a.mdl.dens r * ·) (sum_congr rfl fun z hz => ?_)
    have he : a.mdl.turn univ r z = a.mdl.flip r z := by funext i; simp [Model.turn,Model.flip]
    dsimp only [f,endpoint]
    rw [he,a.mdl.flip_flip r hz]
  rw [e,a.mdl.joint_alt]
  calc
    _ ≤ av a.mdl.states a.mdl.mu (fun z => exp (-(tiny a.b * a.p) * a.hits A z) * g z) := by
      refine sum_le_sum fun z _ => ?_
      dsimp only [av,f]
      simp only [← mul_assoc,← sum_mul]
      exact mul_le_mul_of_nonneg_right (a.skip_all ha z) (mul_nonneg (hw.nn _) (hw.nn _))
    _ ≤ av a.mdl.states a.mdl.mu (fun z =>
        exp (-(tiny a.b * a.p) * (tiny a.b / 4 * A.card)) * g z +
        ((scale a.b * h)^2 * exp (tiny a.b / 4 * A.card)) * exp (-a.hits A z)) :=
      av_le a.mdl.mass_nn fun _ hz => split_hits σ hw A hz
    _ ≤ _ := by
      rw [av_add,av_mul,av_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (both_joint σ hw) (by positivity))
        (mul_le_mul_of_nonneg_left (a.tilt ha) (by positivity))

theorem failure (σ) (hw : Supply a.b h C W) {A} (ha : A ⊆ a.J) (hs : h ≤ 200000*A.card) :
    a.mdl.joint (fun r w => a.miss A r w * a.endpoint σ W r w) ≤ loss a.b h C a.p := by
  have hw' : (h:ℝ) ≤ 200000*A.card := by exact_mod_cast hs
  have he : rareRate a.b * h ≤ tiny a.b / 4 * A.card := by
    unfold rareRate
    linarith only [mul_le_mul_of_nonneg_left hw' (tiny_pos a.hb).le]
  refine (miss_avg σ hw ha).trans ?_
  unfold loss
  rw [mul_comm (C^2),mul_assoc ((scale a.b * h)^2),← exp_add]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [exp_le_exp,missRate]
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg (tiny_pos a.hb).le a.hp.le)]
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [he])) (sq_nonneg _)

end Cfg
end SpherePC
