import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomVariation

namespace OrdinaryPairInput
open Filter Topology

open Real Finset

noncomputable def signedMass (X t Y : ℝ) := ∑ d ∈ Icc 1 ⌊Y⌋₊, G X t d / d

def massOK (X t K : ℝ) : Prop :=
  ∀ Y : ℝ, 1 ≤ Y → Y ≤ X^2 → log X ≤ 2*log Y →
    (∑ d ∈ Icc 1 ⌊Y⌋₊, |G X t d|) ≤ K / log X * Y

theorem mass_transfer {X t K U : ℝ} (hx : 1 < X) (hk : 0 < K)
    (hp : massOK X t K) (hu : 4 ≤ U) (hu' : 4*U ≤ log X) (he : U^3 = log X)
    (Y : ℝ) (hy : 0 < Y) (hl : |log (Y/X)| ≤ 2*U) :
    |signedMass X t Y - signedMass X t X| ≤ 3*K/U := by
  have hx' : 0 < X := by linarith
  have hlog := log_pos hx
  obtain ⟨hy1,hy2,hy3⟩ := scale_point hx hu hu' hy hl
  have comp : K/log X*(1+2*U) ≤ 3*K/U := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hlog (by linarith : 0 < U)]
    have h : (1+2*U)*U ≤ 3*log X := by
      nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg U)]
    linarith [mul_le_mul_of_nonneg_left h hk.le]
  refine le_trans ?_ comp
  rcases le_total X Y with h|h
  · exact (variation X t K X Y hx hk hp hx.le hy2 (by linarith) h).trans
      (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hl).2]) (by positivity))
  · rw [abs_sub_comm]
    have hv := variation X t K Y X hx hk hp hy1 (by nlinarith) hy3 h
    rw [log_div hy.ne' hx'.ne'] at hl
    have hh : log (X/Y) ≤ 2*U := by
      rw [log_div hx'.ne' hy.ne']
      linarith [(abs_le.mp hl).1]
    exact hv.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem error_size {X t K U Y q : ℝ} (hx : 1 < X) (hk : 0 < K)
    (hp : massOK X t K) (hu : 4 ≤ U) (hu' : 4*U ≤ log X) (he : U^3 = log X)
    (hy : 0 < Y) (hl : |log (Y/X)| ≤ 2*U) (hq : 0 ≤ q) (hq' : q ≤ U) :
    (2*q+2)*(∑ d ∈ Icc 1 ⌊Y⌋₊, |G X t d|) ≤ 4*K*Y/U := by
  obtain ⟨hy1,hy2,hy3⟩ := scale_point hx hu hu' hy hl
  refine (mul_le_mul_of_nonneg_left (hp Y hy1 hy2 hy3) (by positivity : 0 ≤ 2*q+2)).trans ?_
  have h : (2*q+2)*U ≤ 4*log X := by
    nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg U)]
  have hu0 : 0 < U := by linarith
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ (log_pos hx) hu0]
  linarith [mul_le_mul_of_nonneg_right h (mul_pos hk hy).le]

end OrdinaryPairInput
