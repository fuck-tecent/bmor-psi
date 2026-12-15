import Conjectures.Goldbach.PcSphericalMeanSquare.Zones

namespace SphMS.SpherePC
noncomputable section
open Finset Function CarryGap UniformPC
variable {α β : Type}

theorem masked_mean [DecidableEq β] {s : Finset α} (key : α → β)
    {f g : α → ℝ} {L : ℝ} (hn : ∀ x, 0 ≤ g x)
    (hg : ∀ x y, key x = key y → g x = g y)
    (h : ∀ x ∈ s, |mean (s.filter (fun y => key y = key x)) f| ≤ L) :
    |mean s (fun x => g x * f x)| ≤ L * mean s g := by
  rw [mean,mean,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (s.card:ℝ)⁻¹),
    mul_left_comm L]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← partition_sum s key (fun x => g x * f x),← partition_sum s key g,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  let t := s.filter (fun y => key y = key x)
  have ht : 0 < (t.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
  have hf : |∑ y ∈ t, f y| ≤ (t.card:ℝ)*L := by
    have hh : |mean t f| ≤ L := h x hx
    rwa [mean,abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht] at hh
  have he (y) (hy : y ∈ t) := hg y x (mem_filter.mp hy).2
  have he' : (∑ y ∈ t, g y*f y) = g x * ∑ y ∈ t, f y := by
    rw [mul_sum]
    exact sum_congr rfl fun y hy => by rw [he y hy]
  change |∑ y ∈ t, g y*f y| ≤ L*∑ y ∈ t, g y
  rw [he',abs_mul,abs_of_nonneg (hn x),sum_congr rfl he,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hf (hn x)).trans_eq (by ring)

namespace Cfg
variable {h : ℕ} (a : Cfg h)
variable {A B C : Finset (Fin h)} {r : Plan (Fin h)}
variable {σ : Fin h → ℤ} {e : ℤ} {D : ℝ} {W V : ℕ → ℝ}

def keep (A B r x) := a.pass A r x * a.pass B r x

def dropRate (A B r) := mean (grid (a.mdl.digits r)) (fun x => 1-a.keep A B r x)

def term (B : Finset (Fin h)) (σ e r) (W V : ℕ → ℝ) (x : Plan (Fin h)) :=
  W (a.sample σ Bᶜ r x) * V (a.sample (other σ e) B r x)

def good (A B σ e r W V) :=
  mean (grid (a.mdl.digits r)) (fun x => a.keep A B r x * a.term B σ e r W V x)

def lost (A B σ e r W) :=
  mean (grid (a.mdl.digits r)) (fun x => (1-a.keep A B r x) * a.term B σ e r W W x)

theorem keep_bit (A B r x) : a.keep A B r x = 0 ∨ a.keep A B r x = 1 := by
  rcases a.pass_bit A r x with h1|h1 <;> rcases a.pass_bit B r x with h2|h2 <;>
    simp [keep,h1,h2]

theorem keep_key (ha : a.Marked A) (hb : a.Marked B) (r x y)
    (he : keyD x = keyD y) : a.keep A B r x = a.keep A B r y := by
  have hz (i) (hi : i ∈ topD h) : x i = y i := by simpa [keyD,hi] using congrFun he i
  unfold keep
  exact congrArg₂ (· * ·)
    (a.pass_eq (fun _ _ => rfl) (fun i hi => hz i (ha.high hi)))
    (a.pass_eq (fun _ _ => rfl) (fun i hi => hz i (hb.high hi)))

theorem drop_nn (A B r) : 0 ≤ a.dropRate A B r := by
  refine mul_nonneg (by positivity) (sum_nonneg fun x _ => ?_)
  rcases a.keep_bit A B r x with h|h <;> simp [h]

theorem drop_le (A B) (hr : r ∈ grid a.mdl.plans) : a.dropRate A B r ≤ 1 := by
  refine mean_const_le (a.digits_ne hr) fun x _ => ?_
  rcases a.keep_bit A B r x with h|h <;> simp [h]

theorem drop_av (ha : a.Marked A) (hb : a.Marked B) :
    av a.mdl.plans a.mdl.prob (a.dropRate A B) ≤ 1024 * Real.exp (-(a.p*h)/4000000) := by
  have hu : av a.mdl.plans a.mdl.prob (a.dropRate A B) ≤
      av a.mdl.plans a.mdl.prob (fun r => a.fail A r + a.fail B r) := by
    refine av_le a.mdl.probW_nn fun r hr => ?_
    unfold fail
    rw [← mean_add]
    refine mean_le fun x _ => ?_
    rcases a.pass_bit A r x with h1|h1 <;> rcases a.pass_bit B r x with h2|h2 <;>
      norm_num [keep,h1,h2]
  rw [av_add] at hu
  linarith only [hu,a.fail_av ha.size,a.fail_av hb.size]

theorem decomposition (A B) (hs : ∀ i, σ i = 1 ∨ σ i = -1) (he : e = -1 ∨ e = 1)
    (hr : r ∈ grid a.mdl.plans) (W) :
    a.B σ e r W W = a.good A B σ e r W W + a.lost A B σ e r W := by
  rw [B_eq hs he hr,good,lost,← mean_add,mean_bijection (a.spin B r) (a.spin B r)
    (fun _ hw => ⟨a.spin_mem B hw,a.spin_twice B hw⟩)
    (fun _ hw => ⟨a.spin_mem B hw,a.spin_twice B hw⟩)]
  refine mean_eq fun x hx => ?_
  rw [dest,a.flip_draw σ B hx]
  change a.term B σ e r W W x = _
  ring

theorem lost_le (ha : a.Marked A) (hb : a.Marked B)
    (hW : Estimate a.b h D W) (hs : ∀ i, σ i = 1 ∨ σ i = -1) (he : e = -1 ∨ e = 1)
    (hr : r ∈ grid a.mdl.plans) :
    |a.lost A B σ e r W| ≤ D * mag h (a.N σ e r) * a.dropRate A B r := by
  apply masked_mean keyD
  · intro x; rcases a.keep_bit A B r x with h|h <;> simp [h]
  · exact fun x y he => congrArg (1-·) (a.keep_key ha hb r x y he)
  · intro x hx
    rw [pin_eq hx]
    exact a.target_estimate hW B hs he hr hx

theorem good_diff (A B σ e r W V) :
    a.good A B σ e r W W - a.good A B σ e r V V =
      a.good A B σ e r (fun x => W x - V x) W + a.good A B σ e r V (fun x => W x - V x) := by
  unfold good term
  rw [← mean_sub,← mean_add]
  exact mean_eq fun _ _ => by ring

end Cfg
end
end SphMS.SpherePC
