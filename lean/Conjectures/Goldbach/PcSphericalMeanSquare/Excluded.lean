import Conjectures.Goldbach.PcSphericalMeanSquare.Masked

namespace SphMS.SpherePC
noncomputable section
open Finset Function CarryGap UniformPC Real
variable {h : ℕ}

theorem young_two {x y q : ℝ} (hq : 0 < q) : x*y ≤ q*x^2 + q⁻¹*y^2 := by
  rw [← div_eq_inv_mul,← sub_le_iff_le_add',le_div_iff₀ hq]
  nlinarith [sq_nonneg (q*x - y),sq_nonneg y,sq_nonneg (q*x)]

namespace Cfg
variable (a : Cfg h)
variable {A B C : Finset (Fin h)} {r : Plan (Fin h)}
variable {σ : Fin h → ℤ} {e : ℤ} {D M : ℝ} {W V : ℕ → ℝ}

def fourth (σ e r) := if 0 < (flips a.J a.o r).card then sing (a.N σ e r)^4 else 0

def badCost (A B σ e r) := if 0 < (flips a.J a.o r).card
  then sing (a.N σ e r)^2 * a.dropRate A B r else 0

theorem badCost_nn (A B σ e r) : 0 ≤ a.badCost A B σ e r := by
  unfold badCost
  split
  · exact mul_nonneg (sq_nonneg _) (a.drop_nn ..)
  · exact le_rfl

theorem fourth_av (hz : a.Zones A B C) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (hm : a.Pay M) (hh : 1 ≤ h) (e : ℤ) :
    av a.mdl.plans a.mdl.prob (a.fourth σ e) ≤ 8*(a.p*h)*M := by
  obtain ⟨T,hT,hM⟩ := hm.good
  refine a.marked_price (a.target_shift hs e) hT hM hh hz.sizeJ
    (fun _ => True) a.mdl.prob_nn a.mdl.prob_one
    (fun _ hi _ _ _ hu => a.prob_fee hi hu) ?_ ?_
  · intro r _
    unfold fourth; split; exact le_rfl; positivity
  · intro r _ h0
    unfold fourth at h0
    split at h0
    · next hf =>
      obtain ⟨i,hi⟩ := card_pos.mp hf
      exact ⟨i,(mem_filter.mp hi).1,trivial,(mem_filter.mp hi).2⟩
    · exact False.elim (lt_irrefl _ h0)

theorem bad_av (hz : a.Zones A B C) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (hm : a.Pay M) (hh : 1 ≤ h) (e : ℤ) :
    av a.mdl.plans a.mdl.prob (a.badCost A B σ e) ≤
      exp (-(a.p*h)/8000000) * (8*(a.p*h)*M + 1024) := by
  let q := exp (-(a.p*h)/8000000)
  have hq : 0 < q := exp_pos _
  have he (r) (hr : r ∈ grid a.mdl.plans) :
      a.badCost A B σ e r ≤ q * a.fourth σ e r + q⁻¹ * a.dropRate A B r := by
    have hd := a.drop_nn A B r
    unfold badCost fourth
    split
    · refine (young_two (x:=sing (a.N σ e r)^2) (y:=a.dropRate A B r) hq).trans ?_
      rw [← pow_mul]
      exact add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left (pow_le_of_le_one hd (a.drop_le A B hr) (by decide))
          (by positivity))
    · simp only [mul_zero,zero_add]
      positivity
  refine (av_le a.mdl.probW_nn he).trans ?_
  rw [av_add,av_mul,av_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (a.fourth_av hz hs hm hh e) hq.le)
    (mul_le_mul_of_nonneg_left (a.drop_av hz.left hz.right) (inv_nonneg.mpr hq.le))).trans_eq ?_
  rw [show exp (-(a.p*h)/4000000) = q*q by
    unfold q; rw [← exp_add]; congr 1; ring]
  change _ = q * _
  field_simp

def lossSq (σ e W V r) := if a.N σ e r = 0 then (0:ℝ)
  else (a.B σ e r W W - a.B σ e r V V)^2

def major (A B σ e) (W V : ℕ → ℝ) (D : ℝ) (r) :=
  4 * (a.good A B σ e r (fun x => W x - V x) W ^ 2 +
    a.good A B σ e r V (fun x => W x - V x) ^ 2) + 8*D^2*a.badCost A B σ e r

theorem major_nn (A B σ e W V D r) : 0 ≤ a.major A B σ e W V D r := by
  have := a.badCost_nn A B σ e r
  unfold major; positivity

theorem loss_le (hz : a.Zones A B C) (hs : ∀ i, σ i = 1 ∨ σ i = -1) (he : e = -1 ∨ e = 1)
    (hW : Estimate a.b h D W) (hV : Estimate a.b h D V)
    (hr : r ∈ grid a.mdl.plans) (hf : 0 < (flips a.J a.o r).card) :
    a.lossSq σ e W V r ≤ a.major A B σ e W V D r := by
  unfold lossSq
  split
  · exact a.major_nn ..
  · next hn =>
    have hw := a.lost_le hz.left hz.right hW hs he hr
    have hv := a.lost_le hz.left hz.right hV hs he hr
    rw [mag,ite_eq_right hn] at hw hv
    have hy := abs_sub _ _ |>.trans (add_le_add hw hv)
    have hd := a.drop_nn A B r
    have hx : (a.lost A B σ e r W - a.lost A B σ e r V)^2 ≤
        4 * D^2 * a.badCost A B σ e r := by
      rw [badCost,ite_eq_left hf]
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
      rw [sq_abs] at h2
      refine h2.trans ?_
      have h3 : a.dropRate A B r ^ 2 ≤ a.dropRate A B r :=
        pow_le_of_le_one hd (a.drop_le A B hr) (by decide)
      linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg (D*sing (a.N σ e r)))]
    rw [a.decomposition A B hs he hr W,a.decomposition A B hs he hr V, add_sub_add_comm,a.good_diff]
    let x := a.good A B σ e r (fun x => W x - V x) W
    let y := a.good A B σ e r V (fun x => W x - V x)
    let z := a.lost A B σ e r W - a.lost A B σ e r V
    change z^2 ≤ _ at hx
    change (x+y+z)^2 ≤ 4 * (x^2+y^2) + _
    nlinarith only [hx,sq_nonneg (x-y),sq_nonneg (x+y-z)]

end Cfg
end
end SphMS.SpherePC
