import Mathlib
open Filter Set
open scoped Topology
namespace HardCap
theorem scalar_limit {a z V : ℝ} {v q : ℕ → ℝ} (ha : 0<a) (hz : 0≤z) (hz1 : z≤1)
    (hv : Tendsto v atTop (𝓝 z)) (hn : ∀ j, 0≤v j) (hq : Tendsto q atTop atTop)
    (hV : Tendsto (fun j => (v j)^a+(v j)^(q j)) atTop (𝓝 V)) :
    z=min (V^(1/a)) 1 := by
  have hbase := hv.rpow_const (Or.inr ha.le)
  have hle : z^a≤V := le_of_tendsto_of_tendsto' hbase hV
    (fun j => le_add_of_nonneg_right (Real.rpow_nonneg (hn j) _))
  rcases hz1.lt_or_eq with hlt | heq
  · let b := (z+1)/2
    have hzb : z<b := by dsimp [b]; linarith
    have hb : b<1 := by dsimp [b]; linarith
    have hpow := (tendsto_rpow_atTop_of_base_lt_one b (by linarith : -1<b) hb).comp hq
    have hzero : Tendsto (fun j => (v j)^(q j)) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun j => Real.rpow_nonneg (hn j) _) _ hpow
      filter_upwards [hv.eventually_lt_const hzb,hq.eventually_ge_atTop 0] with j hj hqj
      exact Real.rpow_le_rpow (hn j) hj.le hqj
    have he : V=z^a := tendsto_nhds_unique hV (by simpa using hbase.add hzero)
    rw [he,←Real.rpow_mul hz,mul_one_div_cancel ha.ne',Real.rpow_one,min_eq_left hz1]
  · subst z
    rw [Real.one_rpow] at hle
    exact (min_eq_right (Real.one_le_rpow hle (one_div_nonneg.mpr ha.le))).symm
end HardCap
