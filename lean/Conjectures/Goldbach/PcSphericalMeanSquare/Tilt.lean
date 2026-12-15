import Conjectures.Goldbach.PcSphericalMeanSquare.Collision

namespace SphMS.SpherePC
noncomputable section
open Finset Function Real CarryGap
variable {ι α : Type} [Fintype ι] [DecidableEq ι]

theorem mean_mul (s : Finset α) (c : ℝ) (f : α → ℝ) :
    mean s (fun x => c * f x) = c * mean s f := by
  rw [mean,mean,← mul_sum,mul_left_comm]

theorem mean_add (s : Finset α) (f g : α → ℝ) :
    mean s (fun x => f x + g x) = mean s f + mean s g := by
  simp only [mean,sum_add_distrib,mul_add]

theorem mean_sub (s : Finset α) (f g : α → ℝ) :
    mean s (fun x => f x - g x) = mean s f - mean s g := by
  simp only [mean,sum_sub_distrib,mul_sub]

theorem mean_abs (s : Finset α) (f : α → ℝ) : |mean s f| ≤ mean s (fun x => |f x|) := by
  rw [mean,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (s.card:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)

theorem av_prod_on {t : ι → Finset α} {w : ι → α → ℝ}
    (hw : ∀ i, ∑ x ∈ t i, w i x = 1) (V : Finset ι) (g : ι → α → ℝ) :
    av t w (fun z => ∏ i ∈ V, g i (z i)) = ∏ i ∈ V, ∑ x ∈ t i, w i x * g i x := by
  let G := fun i x => if i ∈ V then g i x else 1
  have he (z : ι → α) : (∏ i ∈ V, g i (z i)) = ∏ i, G i (z i) := (prod_ite_mem_eq V (fun i => g i (z i))).symm
  simp only [he,av_prod]
  symm
  apply prod_subset_one_on_sdiff (subset_univ _)
  · intro i hi
    simp [G,(mem_sdiff.mp hi).2,hw]
  · intro i hi
    simp [G,hi]

theorem mean_prod_on {t : ι → Finset α} (ht : ∀ i, 0 < (t i).card)
    (V : Finset ι) (g : ι → α → ℝ) :
    mean (grid t) (fun z => ∏ i ∈ V, g i (z i)) = ∏ i ∈ V, mean (t i) (g i) := by
  let w := fun i (_ : α) => ((t i).card:ℝ)⁻¹
  have hw (i) : ∑ x ∈ t i, w i x = 1 := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr (ht i)).ne'
  have he (z) : wt w z = ((grid t).card:ℝ)⁻¹ := by
    simp only [wt,w,grid,Fintype.card_piFinset,Nat.cast_prod,prod_inv_distrib]
  simpa only [av,he,mean,← mul_sum,w] using av_prod_on hw V g

def tilt (n u : ℕ) : ℝ := if u < n then 1/2 else 2

theorem tilt_mean {n m : ℕ} (hm : 0 < m) (h : 24*m ≤ 25*n) :
    mean (range m) (tilt n) ≤ 3/4 := by
  have he (u) : tilt n u = 2 - (if u < n then (3/2:ℝ) else 0) := by
    unfold tilt; split <;> norm_num
  have he' : (range m).filter (fun u => u < n) = range (min m n) := by
    ext; simp [lt_min_iff]
  simp only [mean,he,card_range,inv_mul_le_iff₀ (show 0 < (m:ℝ) from Nat.cast_pos.mpr hm),
    sum_sub_distrib,← sum_filter,he',sum_const,nsmul_eq_mul]
  have hl : (24:ℝ)*m ≤ 25*(min m n : ℕ) := by
    exact_mod_cast (show 24*m ≤ 25*min m n by omega)
  linarith

namespace Cfg
variable {h : ℕ} (a : Cfg h)

theorem digits_pop {r} (hr : r ∈ grid a.mdl.plans) (i) :
    0 < (a.mdl.digits r i).card := by rw [Model.digits,card_range]; exact a.len_pos hr i

theorem digits_ne {r} (hr : r ∈ grid a.mdl.plans) : (grid (a.mdl.digits r)).Nonempty :=
  ⟨_,a.zero_mem hr⟩

theorem center_valid : a.o ∈ grid a.mdl.plans := a.valid_iff.mpr a.bound

theorem fail_point (A r x) :
    1 - a.pass A r x ≤ 512 * ∏ i ∈ a.active A r, tilt (a.len a.o i) (x i) := by
  unfold pass
  split
  · rw [sub_self]
    exact mul_nonneg (by norm_num) (prod_nonneg fun i _ => by unfold tilt; split <;> norm_num)
  · next hn =>
    rw [sub_zero]
    let V := a.active A r
    let P := fun i => x i < a.len a.o i
    have he : (V.filter P).card + (V.filter (fun i => ¬P i)).card = V.card :=
      card_filter_add_card_filter_not ..
    change ¬9 + V.card ≤ 2*(V.filter P).card at hn
    have hk : (V.filter P).card ≤ 9 + (V.filter (fun i => ¬P i)).card := by omega
    change 1 ≤ 512 * ∏ i ∈ V, (if P i then (1/2:ℝ) else 2)
    rw [prod_ite,prod_const,prod_const,one_div,inv_pow,mul_left_comm,← div_eq_inv_mul,
      one_le_div (by positivity),show (512:ℝ) = 2^9 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hk

def fail (A : Finset (Fin h)) (r) :=
  mean (grid (a.mdl.digits r)) (fun x => 1-a.pass A r x)

theorem fail_le (A) {r} (hr : r ∈ grid a.mdl.plans) :
    a.fail A r ≤ 512 * (3/4:ℝ)^(a.active A r).card := by
  refine (mean_le (s := grid (a.mdl.digits r)) (fun x _ => a.fail_point A r x)).trans ?_
  rw [mean_mul,mean_prod_on (a.digits_pop hr) (a.active A r) (fun i => tilt (a.len a.o i))]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← prod_const]
  apply prod_le_prod₀
  · intro i _
    exact mul_nonneg (by positivity) (sum_nonneg fun u _ => by unfold tilt; split <;> norm_num)
  · intro i _
    exact tilt_mean (a.len_pos hr i) (by
      change 24*a.len r i ≤ 25*a.len a.o i
      have := a.length_lb a.center_valid i
      have := a.len_le r i
      omega)

theorem fail_av {A} (ha : h ≤ 1000000*(A ∩ a.J).card) :
    av a.mdl.plans a.mdl.prob (a.fail A) ≤ 512 * exp (-(a.p*h)/4000000) := by
  let g := fun i u => if u ≠ a.o i then (3/4:ℝ) else 1
  have he (r) : (3/4:ℝ)^(a.active A r).card = ∏ i ∈ A ∩ a.J, g i (r i) := by
    simp only [active,flips,← prod_const,prod_filter,g]
  refine (av_le a.mdl.probW_nn (fun r hr => a.fail_le A hr)).trans ?_
  simp only [he,av_mul,av_prod_on a.mdl.prob_one]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hp := a.hp
  have hg (i) (hi : i ∈ A ∩ a.J) :
      (∑ u ∈ a.mdl.plans i, a.mdl.prob i u * g i u) = 1-a.p/4 := by
    have hc : a.o i ∈ a.mdl.plans i := a.mdl.center_mem i
    have ht := a.mdl.prob_one i
    rw [← sum_erase_add _ _ hc,a.prob_o (mem_inter.mp hi).2] at ht
    rw [← sum_erase_add _ _ hc,a.prob_o (mem_inter.mp hi).2,show g i (a.o i) = 1 by simp [g]]
    have h1 : (∑ u ∈ (a.mdl.plans i).erase (a.o i), a.mdl.prob i u * g i u) =
        (∑ u ∈ (a.mdl.plans i).erase (a.o i), a.mdl.prob i u) * (3/4:ℝ) := by
      rw [sum_mul]
      exact sum_congr rfl fun u hu => by simp [g,(mem_erase.mp hu).1]
    rw [h1]
    linarith
  rw [prod_congr rfl hg,prod_const]
  refine (pow_le_pow_left₀ (by linarith [a.hq] : 0 ≤ 1-a.p/4)
    (show 1-a.p/4 ≤ exp (-a.p/4) by linarith [add_one_le_exp (-a.p/4)]) _).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  have hn : (h:ℝ) ≤ 1000000*(A ∩ a.J).card := by exact_mod_cast ha
  nlinarith

end Cfg
end
end SphMS.SpherePC
