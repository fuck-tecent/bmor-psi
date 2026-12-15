import Conjectures.Goldbach.PcSphericalMeanSquare.Smoothing

namespace SphMS.SpherePC.Model
noncomputable section
open Finset Function CarryGap
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C : Finset ι} (m : Model ι)

def bridge (C : Finset ι) (F G : Plan ι → Pair ι → ℝ) :=
  m.joint (fun r z => F r z * G r (m.turn C r z))

theorem bridge_flip (C : Finset ι) (F G) :
    m.bridge C F G = m.bridge C G F := by
  unfold bridge
  rw [m.joint_turn C]
  refine sum_congr rfl fun r _ => congrArg (m.dens r * ·) (sum_congr rfl fun z hz => ?_)
  dsimp
  rw [m.turn_turn _ _ hz,mul_comm]

theorem bridge_half (k : Gate A) (f) {G : Plan ι → Pair ι → ℝ}
    (h : Disjoint A C)
    (hg : ∀ r s z, (∀ i ∉ A, r i = s i) → G r z = G s z) :
    m.bridge C (m.act k f) G = m.bridge C (fun _ => m.smooth k f) G := by
  have he (r s z) (hr : ∀ i ∉ A, r i = s i) :
      G r (m.turn C r z) = G s (m.turn C s z) := by
    rw [hg r s _ hr,m.turn_eq r s z (fun i hi => hr i (disjoint_left.mp h.symm hi))]
  have ht := m.integrate A (m.act k f) (fun r z => G r (m.turn C r z))
    (m.act_eq k f) he
  simpa only [bridge,smooth,mul_comm (G _ _)] using ht

theorem bilateral (k : Gate A) (l : Gate B) (f g)
    (hc : C ⊆ m.J) (ha : Disjoint A C) (hb : Disjoint B C) (hab : Disjoint A B) :
    m.bridge C (m.act k f) (m.act l g) =
      av m.states m.mu (fun z =>
        m.smooth k f z * m.walk C.toList.reverse (m.smooth l g) z) := by
  rw [m.bridge_half k f ha (fun r s z h => m.act_eq l g r s z
    (fun i hi => h i (disjoint_left.mp hab.symm hi))),m.bridge_flip,
    m.bridge_half l g hb (fun _ _ _ _ => rfl),m.bridge_flip]
  have hr := m.reveal (l := C.toList)
    (fun i hi => hc (mem_toList.mp hi)) C.nodup_toList (m.smooth l g)
    (H := fun _ => m.smooth k f) (fun _ _ _ _ _ => rfl)
  rw [toList_toFinset] at hr
  exact hr.trans (m.marginal _)

theorem dot_young (f g : Pair ι → ℝ) {q : ℝ} (hq : 0 < q) :
    av m.states m.mu (fun z => f z * g z) ≤ q * m.energy f + q⁻¹ * m.energy g := by
  simp only [energy,← av_mul,← av_add]
  refine av_le m.mass_nn fun z hz => ?_
  rw [← div_eq_inv_mul,← sub_le_iff_le_add',le_div_iff₀ hq]
  nlinarith [sq_nonneg (q*f z - g z),sq_nonneg (g z),sq_nonneg (q*f z)]

end
end SphMS.SpherePC.Model
