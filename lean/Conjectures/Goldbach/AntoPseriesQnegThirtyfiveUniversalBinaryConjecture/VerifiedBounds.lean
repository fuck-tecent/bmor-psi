import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData

namespace Disc35
open Model

/-- The weights here are evaluated directly from the Phase 1 coefficients.
All six arguments are the real integrals in Models. -/
theorem model_bounds :
    Signed.Bounds (price false) (price true) auxPrice goodMass badMass squareMass := by
  rw [← Source.real_good,← Source.real_bad,← Source.real_squared]
  exact ReplayData.replay_passes

end Disc35

namespace Disc35
open Cert Model

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
/-- Exact numerator remaining at the six frozen integer endpoints. -/
def signedNumerator : ℕ := 103567564151770417849836311398249

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem endpoint_identity :
    upper*bad + auxHi*penalty + signedNumerator = lower*good ∧
    scale*Cert.unit*scale = 10^34 ∧
    3 * 10^34 < 400 * signedNumerator := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
noncomputable def signedGap (l u d f b j : ℝ) := l*f - u*b - d*j

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem certified_gap {l u d f b j : ℝ} (h : Signed.Bounds l u d f b j) :
    (signedNumerator:ℝ) / 10^34 ≤ signedGap l u d f b j := by
  let Q := (scale*Cert.unit:ℝ)
  let S := (scale:ℝ)
  have hq : 0 < Q := by norm_num [Q,scale,Cert.unit]
  have hs : 0 < S := by norm_num [S,scale]
  have hu : (u*Q)*(b*S) ≤ (upper:ℝ)*bad :=
    mul_le_mul h.upperPrice h.errorMass (mul_nonneg h.bnonneg hs.le) (by positivity)
  have hd : (d*Q)*(j*S) ≤ (auxHi:ℝ)*penalty :=
    mul_le_mul h.auxiliary h.squared (mul_nonneg h.jnonneg hs.le) (by positivity)
  have hl : (lower:ℝ)*good ≤ (l*Q)*(f*S) :=
    mul_le_mul h.lowerPrice h.source (by positivity) ((Nat.cast_nonneg _).trans h.lowerPrice)
  have ht : (upper:ℝ)*bad + (auxHi:ℝ)*penalty + signedNumerator = (lower:ℝ)*good :=
    by exact_mod_cast endpoint_identity.1
  have he : Q*S = (10:ℝ)^34 := by unfold Q S; exact_mod_cast endpoint_identity.2.1
  rw [←he, div_le_iff₀ (mul_pos hq hs),signedGap]
  linarith only [hu,hd,hl,ht]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem model_gap : (signedNumerator:ℝ) / 10^34 ≤
    signedGap (price false) (price true) auxPrice goodMass badMass squareMass :=
  certified_gap model_bounds

end Disc35
