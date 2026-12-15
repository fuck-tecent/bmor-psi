import Conjectures.Goldbach.PcSphericalMobiusParity.Middle

open Finset Real CarryGap
noncomputable section
namespace SpherePC.Cfg

variable {h : ℕ} (a : Cfg h)

def bit (A : Finset (Fin h)) (i : Fin h) (z : Pt) : ℝ :=
  if i ∈ A ∧ z = a.mid then 1 else 0

def hits (A : Finset (Fin h)) (z : Pair (Fin h)) := ∑ i, a.bit A i (z i)

def skip (A : Finset (Fin h)) (z : Pair (Fin h)) (i : Fin h) (r : ℕ) : ℝ :=
  if i ∈ A then
    if r = alt (a.o i) ∧ (a.mdl.s i).flip r (z i) ∈ (a.mdl.s i).sqr (a.o i) then 0 else 1
  else 1

theorem skip_le (A z i r) : 0 ≤ a.skip A z i r ∧ a.skip A z i r ≤ 1 := by
  unfold skip; split_ifs <;> norm_num

theorem miss_eq (A r z) : a.miss A r (a.mdl.flip r z) = ∏ i, a.skip A z i (r i) := by
  unfold skip
  rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  rfl

theorem skip_small {A} (ha : A ⊆ a.J) (z i) :
    ∑ r ∈ a.mdl.plans i, a.mdl.eW z i r * a.skip A z i r ≤
      a.mdl.mu i (z i) * exp (-(tiny a.b * a.p) * a.bit A i (z i)) := by
  have hn (r) := a.mdl.edge_nn i r (z i)
  have hu (r) : a.mdl.eW z i r * a.skip A z i r ≤ a.mdl.eW z i r :=
    mul_le_of_le_one_right (hn r) (a.skip_le ..).2
  by_cases h : i ∈ A ∧ z i = a.mid
  · let k := alt (a.o i)
    have hk : k ∈ a.mdl.plans i := mem_range.mpr (Nat.lt_succ_of_le (alt_le (a.bound i) a.hk))
    have hz : a.skip A z i k = 0 := by
      rw [skip,ite_eq_left h.1,h.2,ite_eq_left ⟨rfl,a.mid_other i (alt_le (a.bound i) a.hk)⟩]
    have he : (∑ r ∈ a.mdl.plans i, a.mdl.eW z i r * a.skip A z i r) + tiny a.b * a.p ≤
        a.mdl.mu i (z i) := by
      have he := single_le_sum (f := fun r => a.mdl.eW z i r - a.mdl.eW z i r * a.skip A z i r)
        (fun r _ => sub_nonneg.mpr (hu r)) hk
      rw [hz,mul_zero,sub_zero,sum_sub_distrib] at he
      have hh : tiny a.b * a.p ≤ a.mdl.eW z i k := by
        rw [Model.eW,h.2]; exact a.mid_gain (ha h.1)
      rw [add_comm]
      exact le_sub_iff_add_le.mp (hh.trans he)
    have hm : a.mdl.mu i (z i) ≤ 1 := by
      rw [h.2]
      exact (single_le_sum (f := a.mdl.mu i) (fun u _ => a.mdl.mu_nn i u)
        (a.mid_in i)).trans_eq (a.mdl.mu_sum i)
    rw [bit,ite_eq_left h,mul_one]
    have hh := mul_le_of_le_one_right (mul_nonneg (tiny_pos a.hb).le a.hp.le) hm
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (a.mdl.mu_nn ..))
    linarith only [he,hh]
  · rw [bit,ite_eq_right h,mul_zero,exp_zero,mul_one]
    exact sum_le_sum fun r _ => hu r

theorem skip_all {A} (ha : A ⊆ a.J) (z) :
    av a.mdl.plans (a.mdl.eW z) (fun r => a.miss A r (a.mdl.flip r z)) ≤
      wt a.mdl.mu z * exp (-(tiny a.b * a.p) * a.hits A z) := by
  simp_rw [a.miss_eq]
  rw [av_prod _ _ (a.skip A z),hits,mul_sum,Real.exp_sum,wt,← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (a.mdl.edge_nn ..) (a.skip_le ..).1) (fun i _ => a.skip_small ha z i)

theorem bit_tilt {A} (ha : A ⊆ a.J) (i) :
    ∑ z ∈ a.mdl.states i, a.mdl.mu i z * exp (-a.bit A i z) ≤
      if i ∈ A then exp (-(tiny a.b)/2) else 1 := by
  by_cases hi : i ∈ A
  · have he (z) : a.mdl.mu i z * exp (-a.bit A i z) =
        a.mdl.mu i z - if z = a.mid then a.mdl.mu i z * (1-exp (-1)) else 0 := by
      by_cases hz : z = a.mid <;> simp [bit,hi,hz]; ring
    simp_rw [he]
    rw [sum_sub_distrib,a.mdl.mu_sum,sum_ite_eq',ite_eq_left (a.mid_in i),ite_eq_left hi]
    apply le_trans _ (add_one_le_exp _)
    have hh := mul_le_mul_of_nonneg_left exp_neg_one_le (a.mdl.mu_nn i a.mid)
    linarith only [hh,a.mid_lower (ha hi)]
  · simp [bit,hi,a.mdl.mu_sum]

theorem tilt {A} (ha : A ⊆ a.J) :
    av a.mdl.states a.mdl.mu (fun z => exp (-a.hits A z)) ≤
      exp (-(tiny a.b)/2*A.card) := by
  simp only [hits,← sum_neg_distrib,exp_sum]
  rw [av_prod _ _ (fun i z => exp (-a.bit A i z))]
  refine le_trans (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (a.mdl.mu_nn ..) (exp_pos _).le) (fun i _ => a.bit_tilt ha i)) ?_
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,← exp_nat_mul,mul_comm]

end SpherePC.Cfg
