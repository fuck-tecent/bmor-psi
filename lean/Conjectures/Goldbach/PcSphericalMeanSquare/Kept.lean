import Conjectures.Goldbach.PcSphericalMeanSquare.Excluded

namespace SphMS.SpherePC.Cfg
noncomputable section
open Finset Function CarryGap Real
variable {h : ℕ} (a : Cfg h)
variable {A B C : Finset (Fin h)} {D M : ℝ} {W V : ℕ → ℝ}
variable {σ τ : Fin h → ℤ} {e : ℤ}

theorem turn_groups (hz : a.Zones A B C) (r z) :
    a.mdl.turn A r (a.mdl.turn C r z) = a.mdl.turn Bᶜ r z := by
  rw [hz.cover]
  funext i
  by_cases hi : i ∈ A
  · simp [Model.turn,hi,disjoint_left.mp hz.ac hi]
  · simp [Model.turn,hi]

theorem split_turn (A r z) (σ) (W : ℕ → ℝ) :
    a.both σ W (a.mdl.turn A r z) =
      W (a.sample σ A r (fstD z)) * W (a.sample σ A r (sndD z)) := by
  have h1 : fstD (a.mdl.turn A r z) = a.spin A r (fstD z) := by
    funext i
    by_cases h : i ∈ A <;> simp [fstD,Model.turn,spin,h] <;> rfl
  have h2 : sndD (a.mdl.turn A r z) = a.spin A r (sndD z) := by
    funext i
    by_cases h : i ∈ A <;> simp [sndD,Model.turn,spin,h] <;> rfl
  change W (a.num σ (fstD _)) * W (a.num σ (sndD _)) = _
  rw [h1,h2]; rfl

def action (A σ W) := a.mdl.act (a.check A) (a.both σ W)

theorem good_bridge (hz : a.Zones A B C) (σ e W V) :
    av a.mdl.plans a.mdl.prob (fun r => a.good A B σ e r W V ^ 2) =
      a.mdl.bridge C (a.action B (other σ e) V) (a.action A σ W) := by
  rw [Model.bridge,a.mdl.joint_mean]
  refine sum_congr rfl fun r _ => congrArg (wt a.mdl.prob r * ·) ?_
  change a.good A B σ e r W V ^ 2 = mean (grid (a.mdl.pairs r)) (fun z =>
    a.action B (other σ e) V r z * a.action A σ W r (a.mdl.turn C r z))
  rw [good,mean,mean,mul_pow,a.mdl.pairs_card,Nat.cast_pow,inv_pow]
  congr 1
  rw [← sq_sum_grid]
  refine sum_congr rfl fun z _ => ?_
  have he : (a.check A).val r (a.mdl.turn C r z) = (a.check A).val r z :=
    (a.check A).localize _ _ _ _ (fun _ _ => rfl)
      (fun i hi => ite_eq_right (disjoint_left.mp hz.ac hi))
  simp only [action,Model.act,he,a.turn_groups hz,a.split_turn]
  simp only [check,keep,term,fstD,sndD]
  ring!

def mainRate (b K : ℕ) (t : Tune) :=
  min (speed (Params.fee b K t.T) t.k t.κ / 2) (1/8000000)

theorem mainRate_pos (b K) (t : Tune) : 0 < mainRate b K t :=
  lt_min (half_pos (speed_pos _ t.kp t.pos)) (by norm_num)

def keptCost (D M x : ℝ) := 17 * (D^2 * budget M x) + 1

theorem keptCost_nn {x : ℝ} (D) (hm : 0 < M) (hx : 0 ≤ x) : 0 ≤ keptCost D M x :=
  by exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (budget_nn hm hx))) zero_le_one

theorem bridge_le (t : Tune) (hc : a.cutoff = t.T) (hd : t.early a.b a.d h)
    (hh : 2*t.k^2 ≤ h) (hj : C ⊆ a.J) (hC : Cᶜ.card ≤ h/80000)
    (ha : a.Marked A) (hb : a.Marked B)
    (ha' : Disjoint A C) (hb' : Disjoint B C) (hab : Disjoint A B)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hτ : ∀ i, τ i = 1 ∨ τ i = -1)
    (hW : Estimate a.b h D W) (hV : Estimate a.b h D V)
    (hm : a.Pay M) (hf : t.Normal a.b h (fun x => W x - V x))
    {G} (hG : Estimate a.b h D G) :
    a.mdl.bridge C (a.action B τ G) (a.action A σ (fun x => W x - V x)) ≤
      exp (-mainRate a.b a.K t * (a.p*h)) * keptCost D M (a.p*h) := by
  let q := exp (-(a.pace t/2)*(a.p*h))
  let P := D^2 * budget M (a.p*h)
  have hh0 : 1 ≤ h := (show 0 < 2*t.k^2 by have := t.kp; positivity).trans_le hh
  have hp := a.hp
  have hq : 0 < q := exp_pos _
  have hq' : q ≤ exp (-mainRate a.b a.K t * (a.p*h)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (by positivity))
  have he : exp (-a.pace t * (a.p*h)) = q*q := by
    unfold q; rw [← exp_add]; congr 1; ring
  unfold action
  rw [a.mdl.bilateral _ _ _ _ hj hb' ha' hab.symm]
  have hw := a.walked t hc hd hh hj hC (a.check A) ha' hf σ
  dsimp only at hw
  rw [he] at hw
  refine (a.mdl.dot_young _ _ hq).trans ?_
  have hs := hw.trans (mul_le_mul_of_nonneg_left (add_le_add
    (a.smoothed_error ha hW hV hσ hm hh0) le_rfl) (by positivity))
  refine (add_le_add (mul_le_mul_of_nonneg_left (a.smoothed_one hb hG hτ hm hh0) hq.le)
    (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hq.le))).trans ?_
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right hq' (keptCost_nn D hm.pos (by positivity)))
  unfold keptCost
  field_simp
  <;> ring

theorem other_sign (hs : ∀ i, σ i = 1 ∨ σ i = -1) (e : ℤ) (i) :
    other σ e i = 1 ∨ other σ e i = -1 := by
  unfold other
  split
  · exact hs _
  · rcases hs i with he|he <;> simp [he]

def poly (D M x : ℝ) :=
  8 * keptCost D M x + 8*D^2*(8*x*M + 1024)

theorem major_av (t : Tune) (hc : a.cutoff = t.T) (hd : t.early a.b a.d h)
    (hh : 2*t.k^2 ≤ h) (hz : a.Zones A B C)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (e : ℤ)
    (hW : Estimate a.b h D W) (hV : Estimate a.b h D V)
    (hm : a.Pay M) (hf : t.Normal a.b h (fun x => W x - V x)) :
    av a.mdl.plans a.mdl.prob (a.major A B σ e W V D) ≤
      exp (-mainRate a.b a.K t * (a.p*h)) * poly D M (a.p*h) := by
  have hh0 : 1 ≤ h := (show 0 < 2*t.k^2 by have := t.kp; positivity).trans_le hh
  have h1 := a.bridge_le t hc hd hh hz.center hz.dense hz.left hz.right hz.ac hz.bc hz.ab
    hσ (other_sign hσ e) hW hV hm hf hW
  have h2 := a.bridge_le t hc hd hh hz.center hz.dense hz.right hz.left hz.bc hz.ac hz.ab.symm
    (other_sign hσ e) hσ hW hV hm hf hV
  have hp := a.hp
  have hm0 := hm.pos
  have hbad := (a.bad_av hz hσ hm hh0 e).trans (mul_le_mul_of_nonneg_right
    (show exp (-(a.p*h)/8000000) ≤ exp (-mainRate a.b a.K t * (a.p*h)) from
      exp_le_exp.mpr (by
        have he : mainRate a.b a.K t ≤ 1/8000000 := min_le_right ..
        linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ a.p*h by positivity)]))
    (by positivity))
  unfold major
  rw [av_add,av_mul,av_add,av_mul,a.good_bridge hz,a.good_bridge hz,a.mdl.bridge_flip C
    (a.action B (other σ e) (fun x => W x - V x))]
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0:ℝ)≤4))
    (mul_le_mul_of_nonneg_left hbad (by positivity : 0 ≤ 8*D^2))).trans_eq ?_
  unfold poly
  ring

end
end SphMS.SpherePC.Cfg
