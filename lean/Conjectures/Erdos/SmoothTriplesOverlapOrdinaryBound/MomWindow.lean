import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomPrefix
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomScales

namespace OrdinaryPairInput
open Finset

theorem window_lift (X t K : ℝ) (hx : 64 ≤ Real.log X) (hx0 : 1 < X) (_hk : 0 < K)
    (hc : ∀ (Y : ℝ) (q : ℕ), 0 < Y →
      |Real.log (Y/X)| ≤ 2*(Real.log X)^(1/3:ℝ) →
      0 < q → (q:ℝ) ≤ (Real.log X)^(1/1000:ℝ) →
      |(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (if n.Coprime q then F X t n else 0)) -
        center X t * Principal.dens q * Y| ≤ K*Y/(Real.log X)^(1/3:ℝ)) :
    ∀ (Z : ℝ) (q : ℕ), 0 < Z → |Real.log (Z/X)| ≤ (Real.log X)^(1/3:ℝ) →
      0 < q → (q:ℝ) ≤ (Real.log X)^(1/1000:ℝ) →
      |Principal.win (fun n => if Nat.Coprime n q then F X t n else 0) Z (2*Z) -
        center X t * Principal.dens q * Z| ≤ (3*K)*Z/(Real.log X)^(1/3:ℝ) := by
  intro Z q hz hl hq hq'
  have lo := (cube_scale hx).1
  have h2 : |Real.log (2*Z/X)| ≤ 2*(Real.log X)^(1/3:ℝ) := by
    rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
    have hb := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
    have ha := Real.log_nonneg (by norm_num : 1 ≤ (2:ℝ))
    rw [abs_le] at hl ⊢
    constructor <;> linarith
  have h1 := hc Z q hz (by linarith) hq hq'
  have h3 := hc (2*Z) q (by positivity) h2 hq hq'
  have hf : ⌊Z⌋₊ ≤ ⌊2*Z⌋₊ := Nat.floor_mono (by linarith)
  have eq : Icc 1 ⌊2*Z⌋₊ = Icc 1 ⌊Z⌋₊ ∪ Ioc ⌊Z⌋₊ ⌊2*Z⌋₊ := by
    ext n
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have disj : Disjoint (Icc 1 ⌊Z⌋₊) (Ioc ⌊Z⌋₊ ⌊2*Z⌋₊) := by
    exact disjoint_left.mpr fun _ a b => (mem_Ioc.mp b).1.not_ge (mem_Icc.mp a).2
  rw [eq, sum_union disj] at h3
  unfold Principal.win
  rw [abs_le] at h1 h3 ⊢
  simp only [div_eq_mul_inv] at h1 h3 ⊢
  constructor <;> linarith

end OrdinaryPairInput
