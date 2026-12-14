import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomLogMass
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomEuler
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomShell
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomScales
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomPrefixBound

namespace OrdinaryPairInput
open Filter Topology

open Finset Real

theorem uniform_mass (t : ℝ) (ht : 0 ≤ t) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ,
      1 ≤ Y → Y ≤ X^2 → log X ≤ 2*log Y →
      (∑ d ∈ Icc 1 ⌊Y⌋₊, |G X t d|) ≤ K / log X * Y := by
  obtain ⟨C,hc,h⟩ := G_mass t ht
  have ha : 0 < log 4 := Real.log_pos (by norm_num)
  refine ⟨2*((log 4+1)*C),by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with X he hx
  intro Y hy hy' hy''
  have he' : ∑ d ∈ Icc 1 ⌊Y⌋₊, |G X t d| / d ≤ C := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) he
    exact Icc_subset_Icc_right (Nat.floor_mono hy')
  have lm := log_mass (fun d => |G X t d|) (fun _ => abs_nonneg _)
    (fun d hd => by simp [G,hd]) (G_div X t ht) Y (log 4) C hy ha.le hc.le he' theta_upper
  have hb := prefix_bound _ (fun d => abs_nonneg (G X t d)) Y C hy he' lm
  rw [div_mul_eq_mul_div, le_div_iff₀ (log_pos hx)]
  linarith [mul_le_mul_of_nonneg_left hy'' (show 0 ≤ ∑ d ∈ Icc 1 ⌊Y⌋₊, |G X t d| by positivity)]

theorem variation (X t K a b : ℝ) (hx : 1 < X) (hk : 0 < K)
    (hp : ∀ Y : ℝ, 1 ≤ Y → Y ≤ X^2 → log X ≤ 2*log Y →
      (∑ d ∈ Icc 1 ⌊Y⌋₊, |G X t d|) ≤ K / log X * Y)
    (ha : 1 ≤ a) (hb : b ≤ X^2) (ha' : log X ≤ 2*log a) (hab : a ≤ b) :
    |(∑ d ∈ Icc 1 ⌊b⌋₊, G X t d / d) - (∑ d ∈ Icc 1 ⌊a⌋₊, G X t d / d)| ≤
      K / log X * (1+log (b/a)) := by
  have l := log_pos hx
  have hs := shell (fun d => |G X t d|) (fun d => abs_nonneg _) a b (K/log X)
    ha hab (by positivity) (fun x hax hxb => hp x (ha.trans hax) (hxb.trans hb)
      (by linarith [Real.log_le_log (by linarith : 0 < a) hax]))
  have eq : Icc 1 ⌊b⌋₊ = Icc 1 ⌊a⌋₊ ∪ Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    have := Nat.floor_mono hab
    ext d
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have dis : Disjoint (Icc 1 ⌊a⌋₊) (Ioc ⌊a⌋₊ ⌊b⌋₊) := by
    rw [disjoint_left]
    intro d hd hd'
    exact (mem_Ioc.mp hd').1.not_ge (mem_Icc.mp hd).2
  rw [eq,sum_union dis,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [abs_div, Nat.abs_cast] using hs

end OrdinaryPairInput
