import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Attenuated
import Conjectures.Goldbach.Ogp05DiskAll.Outer

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

def clipped (L : ℝ) (f g : Fn) (p : G) :=
  if p ∈ largePool L then ratio f g p else (1:ℝ)

lemma clip_frac {f g : Fn} (hf : B f) (hg : B g) (L : ℝ) :
    Fraction (clipped L f g) := by
  intro p
  by_cases hp : p ∈ largePool L
  · simpa only [clipped, hp,ite_true] using ratio_frac hf hg p
  simp [clipped,hp]

lemma clip_cost {f g : Fn} (hf : B f) (hg : B g) {L : ℝ} (hl : 1 ≤ L)
    (h1 : bigLoss L f ≤ b * log L) (h2 : bigLoss L g ≤ b * log L) :
    cost (clipped L f g) (band 1 L) ≤ 2*b*log L := by
  have he : cost (clipped L f g) (band 1 L) = cost (clipped L f g) (largePool L) := by
    symm
    exact sum_subset (in_pool hl) (by intro p _ hp; simp [clipped,hp])
  rw [he]
  refine le_trans ?_ ((add_le_add h1 h2).trans_eq (by ring))
  unfold bigLoss cost
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [clipped,ite_eq_left hp,← add_div]
  apply div_le_div_of_nonneg_right _ (N_nn _)
  unfold ratio
  nlinarith [mul_nonneg (sub_nonneg.mpr (hf.2.1 p)) (sub_nonneg.mpr (hg.2.1 p))]

namespace Columns
variable {L : ℝ} (c : Columns L)

lemma dmass_clip (f g : Fn) {z : G} (hz : z.primeFactors ⊆ c.pool ∪ c.pads) :
    dmass (clipped L f g) z = dmass (ratio f g) z := by
  unfold dmass rprod
  congr 1
  exact prod_congr rfl fun p hp => ite_eq_left (c.union_strong (hz hp))

lemma main_clip (f g : Fn) : c.mainMass (clipped L f g) = c.mainMass (ratio f g) := by
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro q hq
  rw [qmass,qmass,c.dmass_clip f g ((c.tuple_sub d).trans subset_union_left),
    c.dmass_clip f g ((c.products_sub (c.Q_sub hq)).trans subset_union_right)]

theorem heavy_columns :
    ∀ᶠ L : ℝ in atTop, ∀ f g : Fn, B f → B g →
      bigLoss L f ≤ b * log L → bigLoss L g ≤ b * log L →
      ∃ c : Columns L, c.Regular ∧
        L^(-11*b) * (c.S*c.V) / 2 ≤ c.mainMass (ratio f g) := by
  filter_upwards [eventually_columns,eventually_regular,eventually_ge_atTop (1:ℝ)] with L h hc hl
  intro f g hf hg h1 h2
  obtain ⟨c,he⟩ := h _ (clip_frac hf hg L) (clip_cost hf hg hl h1 h2)
  refine ⟨c,hc c,?_⟩
  rw [← c.main_clip f g]
  exact c.mainMass_lower (hc c) he

end Columns
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

section
variable {X L : ℝ} {f g : Fn} {j : ℕ} {η q : G} (D : GaussDisk.Data X L f g j η q)

include D in
lemma X_big : exp (L^200000) ≤ X :=
  (exp_le_exp.mpr (log_scale D.hx D.large D.scale)).trans_eq
    (exp_log (by linarith [D.hx] : 0 < X))

include D in
lemma X_cover : exp (L^200000/2) ≤ X :=
  (exp_le_exp.mpr (half_le_self (pow_nonneg (zero_lt_one.trans D.large).le 200000))).trans
    (X_big D)

include D in
lemma eta_le : SmallShift L η := by
  refine ⟨fun h => ?_,D.eta2.trans (Real.rpow_le_self_of_one_le D.large.le (by norm_num))⟩
  have he := D.eta1
  norm_num [h] at he

include D in
lemma eta_X : N η ≤ X := by
  have he := (eta_le D).2
  exact he.trans ((le_self_pow₀ D.large.le (by decide : 200000 ≠ 0)).trans
    ((log_scale D.hx D.large D.scale).trans (log_le_self (by linarith [D.hx]))))

end

lemma corr_shifted {X : ℝ} (hx : 0 ≤ X) (η q β : G) (he : N η ≤ X)
    {f g : Fn} (hf : B f) (hg : B g) :
    ‖corr X f g η q β‖ ≤ ∑ n ∈ disk (4*X), ‖f n‖ ∧
      ‖corr X f g η q β‖ ≤ ∑ n ∈ disk (4*X), ‖g n‖ := by
  constructor
  · refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun n => ‖f n‖)
      (fun n _ => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hg.2.1 _))).trans ?_)
    exact sum_le_sum_of_subset_of_nonneg (fun n hn =>
      mem_disk.mpr ((mem_coset.mp hn).1.trans (by linarith))) (fun _ _ _ => norm_nonneg _)
  · refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun n => ‖g (n+η)‖)
      (fun n _ => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hf.2.1 _))).trans ?_)
    rw [← sum_image (f:=fun n => ‖g n‖) (g:=fun n => n+η) (by intro x _ y _ h; exact add_right_cancel h)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    exact mem_disk.mpr ((N_add n η).trans (by linarith [(mem_coset.mp hn).1]))

def DenseGoal : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ X : ℝ, ∀ (f g : Fn) (j : ℕ) (η q β : G),
    GaussDisk.Data X L f g j η q → ∀ c : Columns L, c.Regular →
    L^(-11*b) * (c.S*c.V) / 2 ≤ c.mainMass (ratio f g) →
    ‖corr X f g η q β‖ ≤ C * X * decay L

theorem reduce_dense (hd : DenseGoal) : LargeDisk := by
  obtain ⟨C,hC,hd⟩ := hd
  refine ⟨C+564,by positivity,?_⟩
  filter_upwards [hd,eventually_attenuated,Columns.heavy_columns] with L hd ha hm
  intro X f g j η q β D
  have hx := (exp_pos _).trans_le (X_cover D)
  have hl := zero_lt_one.trans D.large
  have he : 0 ≤ decay L := Real.rpow_nonneg hl.le _
  rw [← le_div_iff₀ (Real.rpow_pos_of_pos hl b),div_eq_mul_inv,← Real.rpow_neg hl.le]
  change _ ≤ (C+564)*X*decay L
  have hs := corr_shifted hx.le η q β (eta_X D) D.hf D.hg
  have hx4 := (X_cover D).trans (show X ≤ 4*X by linarith)
  have hh : 141*(4*X)*decay L ≤ (C+564)*X*decay L := by
    rw [add_mul,add_mul]
    linarith [mul_nonneg (mul_nonneg hC hx.le) he]
  by_cases h1 : b * log L ≤ bigLoss L f
  · exact hs.1.trans ((ha _ hx4 f D.hf h1).trans hh)
  by_cases h2 : b * log L ≤ bigLoss L g
  · exact hs.2.trans ((ha _ hx4 g D.hg h2).trans hh)
  obtain ⟨c,hc,hr⟩ := hm f g D.hf D.hg (le_of_not_ge h1) (le_of_not_ge h2)
  exact (hd X f g j η q β D c hc hr).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx.le) he)
