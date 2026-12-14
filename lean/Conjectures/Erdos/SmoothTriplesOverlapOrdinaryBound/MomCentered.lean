import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomMassTransfer
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomPrefix

namespace OrdinaryPairInput
open Filter Topology

open Real Finset

private theorem unit_density : Principal.dens 1 = 1 := by
  norm_num [Principal.dens, Principal.mask, show Ioc (0:ℕ) 1 = {1} by decide]

theorem centered_est {X t K : ℝ} (hx : 1 < X) (hlx : 64 ≤ log X)
    (hk : 0 < K) (hp : massOK X t K) :
    ∀ (Y : ℝ) (q : ℕ), 0 < Y → |log (Y/X)| ≤ 2*(log X)^(1/3:ℝ) →
      0 < q → (q:ℝ) ≤ (log X)^(1/1000:ℝ) →
      |(∑ n ∈ Icc 1 ⌊Y⌋₊, if n.Coprime q then F X t n else 0) -
        center X t * Principal.dens q * Y| ≤ (11*K)*Y/(log X)^(1/3:ℝ) := by
  intro Y q hy hl hq hq'
  let U := (log X)^(1/3:ℝ)
  obtain ⟨hu, he, hu'⟩ := cube_scale hlx
  change 4 ≤ U at hu
  have hu0 : 0 < U := by linarith
  have hx0 : 0 < X := by linarith
  obtain ⟨hY,_,_⟩ := scale_point hx hu hu' hy hl
  obtain ⟨hqU,hql⟩ := scale_q hlx hu he q hq hq'
  have e := (prefix_est X t Y q hY hq hql).trans
    (error_size hx hk hp hu hu' he hy hl (by positivity) hqU)
  have e₀ := (prefix_est X t X 1 hx.le (by decide) (by simp)).trans
    (error_size hx hk hp hu hu' he hx0 (by simp [hx0.ne',hu0.le]) (by positivity)
      (show ((1:ℕ):ℝ) ≤ U by norm_num; linarith))
  simp [unit_density] at e₀
  have ec : |center X t - D X t X| ≤ 4*K/U := by
    have aux (a b : ℝ) : a / X - b = (a - b * X) / X := by field_simp
    rw [center,avg,aux,abs_div,abs_of_pos hx0,div_le_iff₀ hx0]
    exact e₀.trans_eq (by ring)
  have ev : |D X t Y - D X t X| ≤ 3*K/U := mass_transfer hx hk hp hu hu' he Y hy hl
  have err : |D X t Y - center X t| ≤ 7*K/U := by
    rw [abs_sub_comm] at ec
    exact (abs_sub_le _ _ _).trans ((add_le_add ev ec).trans_eq (by ring))
  obtain ⟨hd,hd'⟩ := Principal.dens01 hq
  refine le_trans (abs_sub_le _ (D X t Y * Principal.dens q * Y) _) ?_
  rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_pos hy, abs_of_nonneg hd]
  have m := mul_le_mul err hd' hd (by positivity)
  exact (add_le_add e (mul_le_mul_of_nonneg_right m hy.le)).trans_eq (by unfold U; ring)

end OrdinaryPairInput
