import Conjectures.Goldbach.PcSphericalMeanSquare.DigitCharts

namespace SphMS.SpherePC
noncomputable section
open Finset Function PCDist PCSphere
variable {h : ℕ}

namespace Cfg
variable (a : Cfg h)
variable {r s x w : Plan (Fin h)} {σ : Fin h → ℤ} {e : ℤ} {C : ℝ} {W : ℕ → ℝ}

def sample (σ A r w) := value a.b (a.draw σ A r w)

theorem transport (hW : Estimate a.b h C W) (σ τ A B s)
    (hr : r ∈ grid a.mdl.plans) (hx : x ∈ grid (a.mdl.digits r))
    {N e : ℤ} (hn : N.natAbs ≤ 2*a.b^h) (he : e = -1 ∨ e = 1)
    (hv : ∀ w ∈ grid (pin (a.mdl.digits r) x), ∀ i, a.draw τ B s w i < a.b)
    (hf : ∀ w ∈ grid (pin (a.mdl.digits r) x),
      (a.sample τ B s w:ℤ) = N + e * a.sample σ A r w) :
    |mean (grid (pin (a.mdl.digits r) x)) (fun w =>
      W (a.sample σ A r w) * W (a.sample τ B s w))| ≤ C * mag h N := by
  let Y := fun y => a.draw τ B s (a.back σ A r y)
  let t := pin (a.span σ r) (a.draw σ A r x)
  have h1 (y) (hy : y ∈ grid t) := ((pin_iff (a.draw_mem σ A hx)).mp hy).1
  have h2 (w) (hw : w ∈ grid (pin (a.mdl.digits r) x)) := ((pin_iff hx).mp hw).1
  have hframe : Frame a.b t N e Y := by
    refine ⟨a.span_cell σ r hr (a.draw_mem σ A hx),hn,he,?_,?_,?_⟩
    · intro y z i h
      exact a.draw_coord _ _ _ _ _ i (a.back_coord σ A r y z i h)
    · exact fun y hy => hv _ (a.pin_back σ A hx hy)
    · intro y hy
      have ht := hf _ (a.pin_back σ A hx hy)
      unfold sample at ht
      rw [a.draw_back σ A r (h1 y hy)] at ht
      exact ht
  have H := hW t N e Y hframe
  rw [mean_bijection (a.draw σ A r) (a.back σ A r)
    (fun w hw => ⟨a.pin_draw σ A hx hw,a.back_draw σ A (h2 w hw)⟩)
    (fun y hy => ⟨a.pin_back σ A hx hy,a.draw_back σ A r (h1 y hy)⟩)] at H
  refine le_trans (le_of_eq (congrArg abs (mean_eq ?_))) H
  intro w hw
  unfold Y
  rw [a.back_draw σ A (h2 w hw)]; rfl

theorem flip_draw (σ A) (hw : w ∈ grid (a.mdl.digits r)) :
    a.move σ r (a.spin A r w) = a.draw σ Aᶜ r w := by
  funext i
  simp only [move,draw,readD,a.spin_flip A hw]

theorem target_estimate (hW : Estimate a.b h C W) (B : Finset (Fin h))
    (hs : ∀ i, σ i = 1 ∨ σ i = -1) (he : e = -1 ∨ e = 1)
    (hr : r ∈ grid a.mdl.plans) (hx : x ∈ grid (a.mdl.digits r)) :
    |mean (grid (pin (a.mdl.digits r) x)) (fun w =>
      W (a.sample σ Bᶜ r w) * W (a.sample (other σ e) B r w))| ≤ C * mag h (a.N σ e r) := by
  apply a.transport hW _ _ _ _ _ hr hx (a.target_shift hs e |>.1 r hr) he
  · intro w hw
    exact a.span_lt _ _ (a.draw_mem _ _ ((pin_iff hx).mp hw).1)
  · intro w hw
    have h := ((pin_iff hx).mp hw).1
    have ht := y_eq hs he (a.spin_mem B h)
    rw [a.flip_draw σ B h] at ht
    exact ht.symm

theorem patch_draw (σ A s r w) :
    a.draw σ A (patch A s r) w = a.draw σ A s w := by
  funext i
  by_cases h : i ∈ A <;> simp [draw,readD,spin,len,patch,h]

theorem gap_val (A) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (hw : w ∈ grid (a.mdl.digits r))
    (hw' : w ∈ grid (a.mdl.digits (patch A s r))) :
    (a.sample σ A s w : ℤ) = a.gap A σ r s + 1 * (a.sample σ A r w:ℤ) := by
  have hval (i) :
      (a.draw σ A s w i:ℤ) = (a.piece σ (patch A s r) i - a.piece σ r i) + a.draw σ A r w i := by
    rw [← a.patch_draw σ A s r w]
    by_cases h : i ∈ A
    · have hev (u) : a.draw σ A u w i = a.move σ u w i := by simp [draw,readD,move,spin,h]
      rw [hev,hev]
      linarith only [(one_digit hs hw i).1,(one_digit hs hw' i).1]
    · simp [draw,readD,spin,h,piece,patch]
  unfold sample gap T value
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,one_mul]
  rw [← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [hval]; ring

theorem pinned_patch {A} (hz : A ∩ a.J ⊆ topD h)
    (hfixed : ∀ i ∉ a.J, s i = r i) (hx : x ∈ grid (a.mdl.digits r))
    (hs : ∀ i ∈ A, x i < a.len s i)
    (hw : w ∈ grid (pin (a.mdl.digits r) x)) :
    w ∈ grid (a.mdl.digits (patch A s r)) := by
  obtain ⟨hw,he⟩ := (pin_iff hx).mp hw
  refine a.dmem.mpr fun i => ?_
  by_cases hi : i ∈ A
  · have h1 : a.len (patch A s r) i = a.len s i := by simp [len,patch,hi]
    rw [h1]
    by_cases hj : i ∈ a.J
    · rw [he i (hz (mem_inter.mpr ⟨hi,hj⟩))]
      exact hs i hi
    · have ht := a.dmem.mp hw i
      simpa [len,hfixed i hj] using ht
  · simpa [len,patch,hi] using a.dmem.mp hw i

theorem repeat_estimate {A} (hz : A ∩ a.J ⊆ topD h)
    (hW : Estimate a.b h C W) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (hr : r ∈ grid a.mdl.plans) (hs' : s ∈ grid a.mdl.plans)
    (hfixed : ∀ i ∉ a.J, s i = r i) (hx : x ∈ grid (a.mdl.digits r))
    (hx' : ∀ i ∈ A, x i < a.len s i) :
    |mean (grid (pin (a.mdl.digits r) x)) (fun w =>
      W (a.sample σ A r w) * W (a.sample σ A s w))| ≤ C * mag h (a.gap A σ r s) := by
  apply a.transport hW _ _ _ _ _ hr hx ((a.gap_shift A hs hr).1 s hs') (Or.inr rfl)
  · intro w hw
    rw [← a.patch_draw σ A s r w]
    exact a.span_lt _ _ (a.draw_mem _ _ (a.pinned_patch hz hfixed hx hx' hw))
  · intro w hw
    exact a.gap_val A hs ((pin_iff hx).mp hw).1 (a.pinned_patch hz hfixed hx hx' hw)

end Cfg
end
end SphMS.SpherePC
