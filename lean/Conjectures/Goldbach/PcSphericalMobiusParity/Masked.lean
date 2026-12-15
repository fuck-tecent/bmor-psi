import Conjectures.Goldbach.PcSphericalMobiusParity.Moment

open Finset Real CarryGap PCDist
noncomputable section
namespace SpherePC

theorem sq_sum_grid {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → Finset ℕ) (f : (ι → ℕ) → ℝ) :
    (∑ z ∈ grid (fun i => t i ×ˢ t i), f (fun i => (z i).1) * f (fun i => (z i).2)) =
    (∑ x ∈ grid t, f x)^2 := by
  rw [pair_sum t t (fun x y => f x * f y),sq,sum_mul_sum]

namespace Cfg
variable {h : ℕ} (a : Cfg h)

def endpoint (σ W r w) := a.both σ W (a.mdl.flip r w)

def masked (σ W r w) := if w ∈ grid (a.mdl.pairs r) then a.endpoint σ W r w else 0

theorem end_eq (σ) (W : ℕ → ℝ) (r w) :
    a.endpoint σ W r w = W (a.dest σ r (fun i => (w i).1)) *
      W (a.dest σ r (fun i => (w i).2)) := rfl

theorem masked_nn (σ) {W} (hn : ∀ n, 0 ≤ W n) (r w) : 0 ≤ a.masked σ W r w := by
  unfold masked
  split
  · exact mul_nonneg (hn _) (hn _)
  · exact le_rfl

theorem cross_eq (σ W r s t) :
    (∑ w ∈ grid (a.mdl.pairs r), a.masked σ W s w * a.masked σ W t w) =
      (∑ x ∈ grid (a.mdl.digits (topPlan r s t)), W (a.dest σ s x) * W (a.dest σ t x))^2 := by
  have eq : (grid (a.mdl.pairs r)).filter (fun w =>
      w ∈ grid (a.mdl.pairs s) ∧ w ∈ grid (a.mdl.pairs t)) =
      grid (a.mdl.pairs (topPlan r s t)) := by
    ext; rw [mem_filter,a.top_pairs]
  rw [← sq_sum_grid _ (fun x => W (a.dest σ s x) * W (a.dest σ t x))]
  change _ = ∑ w ∈ grid (a.mdl.pairs (topPlan r s t)), _
  rw [← eq,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  simp only [masked,end_eq]
  by_cases hs : w ∈ grid (a.mdl.pairs s) <;> by_cases ht : w ∈ grid (a.mdl.pairs t) <;>
    simp only [hs,ht,and_self,and_false,false_and,ite_true,ite_false] <;> ring

variable {a} {C M : ℝ} {W : ℕ → ℝ}

theorem end_first (σ) (hw : Supply a.b h C W)
    {r} (hr : r ∈ grid a.mdl.plans) :
    mean (grid (a.mdl.pairs r)) (a.endpoint σ W r) ≤ C^2 := by
  have hp := a.mdl.pairs_ne hr
  rw [mean,inv_mul_le_iff₀ (Nat.cast_pos.mpr hp.card_pos),a.mdl.pairs_card,Nat.cast_pow]
  have h1 := dest_first σ hw hr
  have he : (∑ w ∈ grid (a.mdl.pairs r), a.endpoint σ W r w) =
      (∑ x ∈ grid (a.mdl.digits r), W (a.dest σ r x))^2 :=
    sq_sum_grid _ (fun x => W (a.dest σ r x))
  rw [he,← mul_pow,mul_comm]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => hw.nn _) h1 _

theorem end_joint (σ) (hw : Supply a.b h C W) :
    a.mdl.joint (a.endpoint σ W) ≤ C^2 := a.mdl.joint_bound fun _ hr => end_first σ hw hr

theorem both_joint (σ) (hw : Supply a.b h C W) :
    av a.mdl.states a.mdl.mu (a.both σ W) ≤ C^2 := by
  rw [← a.mdl.marginal,a.mdl.joint_turn univ]
  have he (r z) : a.mdl.turn univ r z = a.mdl.flip r z := by funext i; simp [Model.turn,Model.flip]
  simp only [he]
  exact end_joint σ hw

theorem diagonal_bound (σ) (hw : Supply a.b h C W) {r s}
    (hr : r ∈ grid a.mdl.plans) (hs : s ∈ grid a.mdl.plans) :
    (∑ x ∈ grid (a.mdl.digits (topPlan r s s)), W (a.dest σ s x) * W (a.dest σ s x)) ≤
      C * (scale a.b * h) * (grid (a.mdl.digits r)).card := by
  let R := topPlan r s s
  have hR := a.top_ok hr hs hs
  have hle : s ≤ R := fun _ => (le_max_left ..).trans (le_max_right ..)
  have h1 : (∑ w ∈ grid (a.mdl.digits R), W (a.dest σ s w)) ≤ C * (grid (a.mdl.digits r)).card := by
    rw [a.window_sum σ hR hle]
    refine le_trans (le_trans (le_of_eq ?_) (hw.first _ (a.regular_window σ hR hle))) ?_
    · refine sum_congr rfl fun x hx => ?_
      rw [dest,((a.window_bij σ hR hle).2 x hx).2]
    · rw [a.window_card σ hR hle]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card fun _ hw =>
        (a.top_mem.mp hw).1)) (zero_le_one.trans hw.hc)
  calc
    _ ≤ ∑ w ∈ grid (a.mdl.digits R), W (a.dest σ s w) * (scale a.b * h) :=
      sum_le_sum fun _ hx => mul_le_mul_of_nonneg_left
        (hw.point _ (a.dest_lt σ (a.top_mem.mp hx).2.1)) (hw.nn _)
    _ ≤ _ := by
      rw [← sum_mul,mul_right_comm C]
      exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (zero_le_one.trans (scale_ge a.hb))
        (Nat.cast_nonneg _))

theorem masked_cross (L : Blocks a) (σ) (hp : 0 < h) (hw : Supply a.b h C W)
    {r} (hr : r ∈ grid a.mdl.plans) {u v} (hu : u ∈ L.marks) (hv : v ∈ L.marks) :
    (∑ w ∈ grid (a.mdl.pairs r),
      a.masked σ W (trial r u) w * a.masked σ W (trial r v) w) ≤
      (singular (a.diff σ r u v)^2 + (if v = u then (scale a.b*h)^2 else 0)) *
        (C^2 * (grid (a.mdl.pairs r)).card) := by
  rw [a.cross_eq,a.mdl.pairs_card,Nat.cast_pow]
  have hn : 0 ≤ ∑ x ∈ grid (a.mdl.digits (topPlan r (trial r u) (trial r v))),
      W (a.dest σ (trial r u) x) * W (a.dest σ (trial r v) x) :=
    sum_nonneg fun _ _ => mul_nonneg (hw.nn _) (hw.nn _)
  by_cases h : v = u
  · subst v
    refine (pow_le_pow_left₀ hn (diagonal_bound σ hw hr (a.trial_ok hr u)) 2).trans_eq ?_
    rw [singular,ite_eq_left ((diff_size L σ hr hu hu).2.mpr rfl),ite_eq_left rfl]
    ring
  · refine (pow_le_pow_left₀ hn (dest_second L σ hp hw hr hu hv (Ne.symm h)) 2).trans_eq ?_
    rw [singular,ite_eq_right (mt (diff_size L σ hr hu hv).2.mp (Ne.symm h)),ite_eq_right h]
    ring

end Cfg
end SpherePC
