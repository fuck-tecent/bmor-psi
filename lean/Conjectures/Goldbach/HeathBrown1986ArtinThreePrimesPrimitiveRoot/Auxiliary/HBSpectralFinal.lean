import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.HBSpectralBound
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.HBSpectralLoss
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.ArtinPaid

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/HBSpectralFinal.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# The unshifted dyadic dispersion estimate

The physical box is defined as in logtrusoul's
Dyadic2kLitHighModulusGhClosure Part055. The two length factors are
kept explicit throughout.
-/

noncomputable section
namespace HBFixedSieve.Spectral
open Filter
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

set_option maxHeartbeats 700000 in
theorem r16_box_bound :
    ∀ᶠ k : ℕ in atTop, let H := (2:ℕ)^k
    ∀ {ρ σ z e C N i : ℕ} [NeZero e] {α t : ℤ} {T : Finset ℕ} {b : ℕ → ℂ} {V : ℝ},
      let P := ρ*(z*σ)
      Odd ρ → Odd (z*σ) → ρ.Coprime (z*σ) → |t*α| = 1 →
      0 < C → C ≤ H^3 → 0 < N → e < P → P ≤ H → i ≤ k →
      (e:ℝ) ≤ 4 * (H:ℝ)^(4/1000000:ℝ) →
      freqBox T V →
      (2:ℝ)^i ≤ (H:ℝ)^(20/1000000:ℝ) * (P:ℝ) →
      V ≤ (H:ℝ)^(20/1000000:ℝ) * (P:ℝ) →
      (H:ℝ)*(2:ℝ)^i*V / ((σ:ℝ)^2*(C:ℝ)^2*ρ) ≤ (H:ℝ)^(20/1000000:ℝ) →
      ‖r16Box 1 ρ σ e N C z α t i T b‖ ≤
        (H:ℝ)^(1/2000:ℝ) * Real.sqrt (2^i) *
          (max 1 (((C:ℝ)/z)^2 / ((ρ:ℝ)*2^i)))^(1/4:ℝ) *
          Real.sqrt (coeffSq T b) := by
  obtain ⟨A,D,hA,hD,hb⟩ := box_budget
  obtain ⟨Q,hQ,hq⟩ := box_bound hA 0 6
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hc := (tendsto_rpow_atTop r6_ιpos).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ht)
  filter_upwards [ht.eventually r6_large, ht.eventually r17_row_ready, r6_slow 0, hb,
    hc.eventually_ge_atTop D, hc.eventually_ge_atTop Q] with
    k hh hr hl hbudget hd hq' H ρ σ z e C N i _ α t T b V P
    hρ hs hcop ht hC hc' hN he hp hi he' hf hu hv hx
  let _ : R6Large H := hh
  have hσ := Nat.pos_of_mul_pos_left hs.pos
  have hz := Nat.pos_of_mul_pos_right hs.pos
  have hP : 0 < P := (hρ.mul hs).pos
  let _ : NeZero (ρ*(z*σ)) := ⟨hP.ne'⟩
  have hL : 1 ≤ (H:ℝ)^(20/1000000:ℝ) := Real.one_le_rpow hh.large.le (by norm_num)
  have hv' := hf.pos
  have hu' : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
  have hT : R15Spec.Broad T V := by
    refine ⟨hv', fun v h => ⟨?_,(hf.2 _ h).2⟩⟩
    linarith [(hf.2 _ h).1]
  obtain ⟨p,ha,res,paid⟩ := hbudget (b:=b) hρ hs hcop ht hT he hp hi hL hu hv
  refine (hq hρ.pos hσ hz hC hN ht hT p ha res paid).trans ?_
  have hρ' := (Nat.le_of_dvd hP (dvd_mul_right ρ (z*σ))).trans hp
  have hσ' := (Nat.le_of_dvd hP ((dvd_mul_left σ z).trans (dvd_mul_left (z*σ) ρ))).trans hp
  have hX := xScale_pos hρ.pos hσ 0 (Nat.cast_pos.mpr hC) (zero_lt_one.trans_le hu') hv'
  have hE := scale_loss hl hσ' hρ' hc' hu' hf.1 hX hx
  have hd' : R6Up H D r6ι := ⟨zero_le_one.trans hD,hd⟩
  have hq'' : R6Up H Q r6ι := ⟨zero_le_one.trans hQ,hq'⟩
  exact absorb (F:=coeffSq T b)
    (Z:=(max 1 (((C:ℝ)/z)^2 / ((ρ:ℝ)*2^i)))^(1/4:ℝ))
    hl hr hE hd' hq'' (Nat.cast_pos.mpr hP) (by positivity) (by positivity) he'
    (by positivity) hv'.le hu hv

end HBFixedSieve.Spectral
