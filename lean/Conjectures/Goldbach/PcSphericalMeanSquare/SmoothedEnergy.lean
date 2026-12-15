import Conjectures.Goldbach.PcSphericalMeanSquare.PairCells

namespace SphMS.SpherePC
noncomputable section
open Finset Function CarryGap PCDist
variable {ι α : Type} [Fintype ι] [DecidableEq ι]

theorem av_le_support {t : ι → Finset α} {w : ι → α → ℝ}
    (hw : ∀ z ∈ grid t, 0 ≤ wt w z) {f g : (ι → α) → ℝ}
    (h : ∀ z ∈ grid t, wt w z ≠ 0 → f z ≤ g z) : av t w f ≤ av t w g := by
  apply sum_le_sum
  intro z hz
  by_cases he : wt w z = 0
  · simp [he]
  · exact mul_le_mul_of_nonneg_left (h z hz he) (hw z hz)

theorem Model.energy_sub (m : Model ι) (f g : Pair ι → ℝ) :
    m.energy (fun z => f z - g z) ≤ 2 * (m.energy f + m.energy g) := by
  simp only [Model.energy,← av_add,← av_mul]
  exact av_le m.mass_nn fun z _ => by nlinarith [sq_nonneg (f z + g z)]

theorem Model.smooth_sub (m : Model ι) {A : Finset ι} (k : Gate A) (f g : Pair ι → ℝ) :
    m.smooth k (fun z => f z - g z) = fun z => m.smooth k f z - m.smooth k g z := by
  funext z
  simp only [Model.smooth,Model.act,mul_sub,av_sub]

namespace Cfg
variable {h : ℕ} (a : Cfg h)
variable {r s : Plan (Fin h)} {σ : Fin h → ℤ} {C : ℝ} {W V : ℕ → ℝ} {A : Finset (Fin h)}

structure Marked (A : Finset (Fin h)) : Prop where
  high : A ∩ a.J ⊆ topD h
  size : h ≤ 1000000*(A ∩ a.J).card

structure Pay (M : ℝ) : Prop where
  pos : 0 < M
  good : ∃ B, Suitable a.b a.d a.K B ∧ Prices B M

variable {M : ℝ}

theorem pinned_charge (ha : a.Marked A)
    (hW : Estimate a.b h C W) (hV : Estimate a.b h C V)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hr : r ∈ grid a.mdl.plans) (hw : wt a.mdl.prob r ≠ 0)
    {z} (hz : z ∈ grid (a.mdl.pairs r)) (hm : a.Pay M) (hh : 1 ≤ h) :
    let F := a.mdl.act (a.check A) (a.double σ W V)
    let t := grid (Model.cut (a.mdl.pairs r) (topD h) z)
    mean t (fun w => av a.mdl.plans (a.mdl.post A w) (fun s => F r w * F s w)) ≤
      C^2 * budget M (a.p*h) := by
  intro F t
  obtain ⟨B,hB,hp⟩ := hm.good
  have he (w) (hw' : w ∈ t) : a.mdl.post A w = a.mdl.post A z :=
    a.mdl.post_eq (fun i hi => a.cut_high hw' i (ha.high hi))
  have he' (w) (hw' : w ∈ t) :
      av a.mdl.plans (a.mdl.post A w) (fun s => F r w * F s w) =
      av a.mdl.plans (a.mdl.post A z) (fun s => F r w * F s w) := by rw [he w hw']
  rw [mean_eq he',mean_av t a.mdl.plans _ (fun w s => F r w * F s w)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (a.charge_avg hσ hB hp hm.pos hh ha.size hr z) (sq_nonneg C))
  rw [← av_mul]
  exact av_le_support (a.mdl.postW_nn A z) fun s hs hv =>
    a.cut_acts ha.high hW hV hσ hr hw hz hs hv

theorem smoothed_double (ha : a.Marked A)
    (hW : Estimate a.b h C W) (hV : Estimate a.b h C V)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hm : a.Pay M) (hh : 1 ≤ h) :
    a.mdl.energy (a.mdl.smooth (a.check A) (a.double σ W V)) ≤ C^2 * budget M (a.p*h) := by
  rw [a.mdl.smooth_sq,a.mdl.joint_mean]
  refine le_trans ?_ (le_of_eq (av_const a.mdl.probW_sum _))
  apply av_le_support a.mdl.probW_nn
  intro r hr hw
  rw [mean,inv_mul_le_iff₀ (Nat.cast_pos.mpr (a.mdl.pairs_ne hr).card_pos)]
  apply partition_bound _ (Model.restrict (topD h))
  intro z hz
  have hp := a.pinned_charge ha hW hV hσ hr hw hz hm hh
  have he : 0 < ((grid (Model.cut (a.mdl.pairs r) (topD h) z)).card:ℝ) := by
    rw [← Model.cut_eq _ hz]
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩)
  dsimp only at hp
  rw [mean,inv_mul_le_iff₀ he] at hp
  rw [Model.cut_eq _ hz]
  exact hp

theorem smoothed_one (ha : a.Marked A) (hW : Estimate a.b h C W)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hm : a.Pay M) (hh : 1 ≤ h) :
    a.mdl.energy (a.mdl.smooth (a.check A) (a.both σ W)) ≤ C^2 * budget M (a.p*h) :=
  a.smoothed_double ha hW hW hσ hm hh

theorem smoothed_error (ha : a.Marked A)
    (hW : Estimate a.b h C W) (hV : Estimate a.b h C V)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hm : a.Pay M) (hh : 1 ≤ h) :
    a.mdl.energy (a.mdl.smooth (a.check A) (a.both σ (fun x => W x - V x))) ≤
      16 * (C^2 * budget M (a.p*h)) := by
  have he : a.both σ (fun x => W x - V x) =
      fun z => (a.double σ W W z - a.double σ W V z) -
        (a.double σ V W z - a.double σ V V z) := by
    funext z
    simp only [both,double]
    ring!
  rw [he,a.mdl.smooth_sub,a.mdl.smooth_sub,a.mdl.smooth_sub]
  refine (a.mdl.energy_sub _ _).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (a.mdl.energy_sub _ _) (a.mdl.energy_sub _ _)) (by norm_num : (0:ℝ)≤2))
  linarith only [a.smoothed_double ha hW hW hσ hm hh,a.smoothed_double ha hW hV hσ hm hh,
    a.smoothed_double ha hV hW hσ hm hh,a.smoothed_double ha hV hV hσ hm hh]

end Cfg
end
end SphMS.SpherePC
