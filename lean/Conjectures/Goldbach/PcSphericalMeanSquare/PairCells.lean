import Conjectures.Goldbach.PcSphericalMeanSquare.Transport

namespace SphMS.SpherePC
noncomputable section
open Finset Function CarryGap PCDist
variable {ι α : Type} [Fintype ι] [DecidableEq ι]

theorem mean_pair (t s : ι → Finset ℕ) (f g : Plan ι → ℝ) :
    mean (grid (fun i => t i ×ˢ s i)) (fun z => f (fun i => (z i).1) * g (fun i => (z i).2)) =
      mean (grid t) f * mean (grid s) g := by
  have hc : (grid (fun i => t i ×ˢ s i)).card = (grid t).card * (grid s).card := by
    simp only [grid,Fintype.card_piFinset,card_product,prod_mul_distrib]
  rw [mean,mean,mean,hc,Nat.cast_mul,mul_inv,pair_sum t s (fun x y => f x * g y)]
  simp only [← mul_sum,← sum_mul]
  ring

theorem mean_av (s : Finset α) (t : ι → Finset ℕ) (w)
    (F : α → Plan ι → ℝ) :
    mean s (fun z => av t w (F z)) = av t w (fun r => mean s (fun z => F z r)) := by
  unfold av mean
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [← mul_sum,mul_left_comm]

def fstD (z : Pair ι) := fun i => (z i).1
def sndD (z : Pair ι) := fun i => (z i).2

namespace Cfg
variable {h : ℕ} (a : Cfg h)
variable {r s : Plan (Fin h)} {σ : Fin h → ℤ} {C : ℝ} {W V : ℕ → ℝ} {A : Finset (Fin h)}

def double (σ : Fin h → ℤ) (F G : ℕ → ℝ) (z : Pair (Fin h)) :=
  F (a.num σ (fstD z)) * G (a.num σ (sndD z))

theorem split_pair {z} (hz : z ∈ grid (a.mdl.pairs r)) :
    fstD z ∈ grid (a.mdl.digits r) ∧ sndD z ∈ grid (a.mdl.digits r) := by
  exact ⟨mem.mpr fun i => (mem_product.mp (mem.mp hz i)).1,
    mem.mpr fun i => (mem_product.mp (mem.mp hz i)).2⟩

theorem cut_split (r z) :
    Model.cut (a.mdl.pairs r) (topD h) z =
      fun i => pin (a.mdl.digits r) (fstD z) i ×ˢ pin (a.mdl.digits r) (sndD z) i := by
  funext i
  by_cases hi : i ∈ topD h
  · simp [Model.cut,hi,pin,fstD,sndD]
  · simp [Model.cut,hi,pin,Model.pairs,Model.digits,Params.sqr]

theorem cut_high {z w} (hw : w ∈ grid (Model.cut (a.mdl.pairs r) (topD h) z))
    (i) (hi : i ∈ topD h) : w i = z i := by
  simpa [Model.cut,hi] using mem.mp hw i

theorem check_high {z w} (ha : A ∩ a.J ⊆ topD h) (s)
    (he : ∀ i ∈ topD h, w i = z i) : (a.check A).val s w = (a.check A).val s z := by
  exact congrArg₂ (· * ·)
    (a.pass_eq (fun _ _ => rfl) (fun i hi => congrArg Prod.fst (he i (ha hi))))
    (a.pass_eq (fun _ _ => rfl) (fun i hi => congrArg Prod.snd (he i (ha hi))))

theorem cut_repeat (ha : A ∩ a.J ⊆ topD h)
    (hW : Estimate a.b h C W) (hV : Estimate a.b h C V)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hr : r ∈ grid a.mdl.plans) (hw : wt a.mdl.prob r ≠ 0)
    {z} (hz : z ∈ grid (a.mdl.pairs r))
    (hs : s ∈ grid a.mdl.plans) (hv : wt (a.mdl.post A z) s ≠ 0) :
    let F := a.double σ W V
    let t := grid (Model.cut (a.mdl.pairs r) (topD h) z)
    mean t (fun w => F (a.mdl.turn A r w) * F (a.mdl.turn A s w)) ≤
      C^2 * bill h (a.gap A σ r s) := by
  intro F t
  have hfix (i) (hi : i ∉ a.J) : s i = r i :=
    (a.fixed_post hv i hi).trans (a.fixed_plan hw i hi).symm
  have hp (i) (hi : i ∈ A) := a.post_support hr hw hz hs hv i hi
  obtain ⟨h1,h2⟩ := a.split_pair hz
  have hf := a.repeat_estimate ha hW hσ hr hs hfix h1
    (fun i hi => mem_range.mp (mem_product.mp (hp i hi)).1)
  have hg := a.repeat_estimate ha hV hσ hr hs hfix h2
    (fun i hi => mem_range.mp (mem_product.mp (hp i hi)).2)
  let f := fun w => W (a.sample σ A r w) * W (a.sample σ A s w)
  let g := fun w => V (a.sample σ A r w) * V (a.sample σ A s w)
  let u := pin (a.mdl.digits r) (fstD z)
  let v := pin (a.mdl.digits r) (sndD z)
  have he : mean t (fun w => F (a.mdl.turn A r w) * F (a.mdl.turn A s w)) =
      mean (grid u) f * mean (grid v) g := by
    unfold t
    rw [a.cut_split,← mean_pair]
    refine mean_eq fun w _ => ?_
    have e1 (r) : fstD (a.mdl.turn A r w) = a.spin A r (fstD w) := by
      funext i
      by_cases h : i ∈ A <;> simp [fstD,Model.turn,spin,h] <;> rfl
    have e2 (r) : sndD (a.mdl.turn A r w) = a.spin A r (sndD w) := by
      funext i
      by_cases h : i ∈ A <;> simp [sndD,Model.turn,spin,h] <;> rfl
    simp only [F,double,e1,e2]
    change (W (a.sample σ A r (fstD w))*V (a.sample σ A r (sndD w))) *
      (W (a.sample σ A s (fstD w))*V (a.sample σ A s (sndD w))) =
      f (fstD w) * g (sndD w)
    unfold f g; ring
  rw [he]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul hf hg (abs_nonneg _) ((abs_nonneg _).trans hf)).trans ?_
  rw [← sq,mul_pow]
  exact mul_le_mul_of_nonneg_left (mag_sq _ _) (sq_nonneg _)

theorem cut_acts (ha : A ∩ a.J ⊆ topD h)
    (hW : Estimate a.b h C W) (hV : Estimate a.b h C V)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hr : r ∈ grid a.mdl.plans) (hw : wt a.mdl.prob r ≠ 0)
    {z} (hz : z ∈ grid (a.mdl.pairs r))
    (hs : s ∈ grid a.mdl.plans) (hv : wt (a.mdl.post A z) s ≠ 0) :
    let F := a.mdl.act (a.check A) (a.double σ W V)
    let t := grid (Model.cut (a.mdl.pairs r) (topD h) z)
    mean t (fun w => F r w * F s w) ≤ C^2 * a.charge A σ r z s := by
  intro F t
  have he (w) (hw' : w ∈ t) :
      F r w * F s w = (a.check A).val r z * (a.check A).val s z *
        (a.double σ W V (a.mdl.turn A r w) * a.double σ W V (a.mdl.turn A s w)) := by
    unfold F Model.act
    rw [a.check_high ha r (a.cut_high hw'),a.check_high ha s (a.cut_high hw')]
    ring
  rw [mean_eq he,mean_mul,charge]
  rcases (a.check A).bit r z with h1|h1 <;> rcases (a.check A).bit s z with h2|h2 <;>
    simp only [h1,h2,ne_eq,not_true_eq_false,one_ne_zero,not_false_eq_true,and_self,and_false,
      false_and,ite_false,ite_true,zero_mul,mul_zero,one_mul,le_refl]
  exact a.cut_repeat ha hW hV hσ hr hw hz hs hv

end Cfg
end
end SphMS.SpherePC
