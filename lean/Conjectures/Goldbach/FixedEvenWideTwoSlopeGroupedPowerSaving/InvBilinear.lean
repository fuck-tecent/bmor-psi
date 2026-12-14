import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.EnergyFourier
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.EnergyProject
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.PhaseReduce

/-! The paired inverse phases have a single modulus. The two energies
can be projected to different divisors of that modulus. -/

open Finset
noncomputable section
namespace Slope

private theorem inv_size {X : ℝ} (hX : 1000000 ≤ X)
    {b y s r : ℕ} (hb : (b:ℝ) ≤ 2*X^9000) (hy : (y:ℝ) ≤ 2*X^20000)
    (hs : (s:ℝ) ≤ 2*X^10080) (hr : (r:ℝ) ≤ 2*X^10080)
    {I T : Finset ℕ} (hi : (I.card:ℝ) ≤ 2*X^10923) (ht : (T.card:ℝ) ≤ 2*X^10080) :
    (I.card:ℝ)^12 * (T.card:ℝ)^8 * ((b*y*s*r:ℕ):ℝ) ≤ X^260879 := by
  have hx : 0 ≤ X := by linarith
  have hc : (2:ℝ)^24 ≤ X^3 :=
    le_trans (b := (1000000:ℝ)^3) (by norm_num) (pow_le_pow_left₀ (by norm_num) hX _)
  push_cast
  calc
    _ ≤ (2*X^10923)^12 * (2*X^10080)^8 *
        (2*X^9000 * (2*X^20000) * (2*X^10080) * (2*X^10080)) := by gcongr
    _ = 2^24 * X^260876 := by ring
    _ ≤ X^3 * X^260876 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = X^260879 := by rw [← pow_add]

theorem inv_bilinear {X : ℝ} (hX : 1000000 ≤ X)
    {a b y s r : ℕ} (hb : 0 < b) (hb' : (b:ℝ) ≤ 2*X^9000) (hy : 0 < y) (hy' : (y:ℝ) ≤ 2*X^20000)
    (hs : 0 < s) (hs' : (s:ℝ) ≤ 2*X^10080) (hr : 0 < r) (hr' : (r:ℝ) ≤ 2*X^10080)
    (U S I T : Finset ℕ) (hU : (U.card:ℝ) ≤ 2*X^10923) (hS : (S.card:ℝ) ≤ 2*X^10080)
    (hi : I ⊆ U) (ht : T ⊆ S) (htc : ∀ t ∈ T, Nat.Coprime t (b*y*s*r))
    (C E : ℕ → ℤ) (z : ℤ)
    (hz : ∀ u ∈ I, (a : ZMod y) * u * (((r:ℤ)*C u - (s:ℤ)*E u : ℤ) : ZMod y) = (z : ZMod y))
    (p w : ℕ → ℂ) (hp : ∀ u ∈ I, ‖p u‖ ≤ 1) (hw : ∀ t ∈ T, ‖w t‖ ≤ 1/X^160) :
    (X^160 * ‖∑ u ∈ I, ∑ t ∈ T, p u * w t *
      (invPhase (b*y*s) (C u) t * star (invPhase (b*y*r) (E u) t))‖)^16 ≤
      X^260879 * hits 2 U y z * hits 4 S (y*s*r) 1 := by
  have hx : 0 < X := by linarith
  let : NeZero (b*y*s*r) := ⟨by positivity⟩
  let f (u : ℕ) : ZMod (b*y*s*r) := (((r:ℤ)*C u - (s:ℤ)*E u : ℤ) : ZMod (b*y*s*r))
  let g (t : ℕ) : ZMod (b*y*s*r) := (t : ZMod (b*y*s*r))⁻¹
  let v (t : ℕ) := ((X^160 : ℝ) : ℂ) * w t
  have hv (t : ℕ) (ht' : t ∈ T) : ‖v t‖ ≤ 1 := by
    unfold v
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hw t ht') (by positivity)).trans_eq
      (mul_one_div_cancel (by positivity))
  have hd : y ∣ b*y*s*r := ⟨b*s*r, by ring⟩
  have hd' : y*s*r ∣ b*y*s*r := ⟨b, by ring⟩
  have hf : energy 2 I f ≤ hits 2 U y z := by
    refine energy_le_hits hd I U hi f a z fun u hu => ?_
    unfold f
    rw [← ZMod.castHom_apply (h := hd), map_intCast]
    exact hz u hu
  have hg : energy 4 T g ≤ hits 4 S (y*s*r) 1 := by
    refine energy_le_hits hd' T S ht g 1 1 fun t ht' => ?_
    unfold g
    rw [Nat.cast_one, one_mul, Int.cast_one, ← ZMod.castHom_apply (h := hd')]
    simpa only [map_mul, map_natCast, map_one] using
      congrArg (ZMod.castHom hd' (ZMod (y*s*r))) (ZMod.coe_mul_inv_eq_one _ (htc t ht'))
  have hi' : (I.card:ℝ) ≤ 2*X^10923 :=
    le_trans (Nat.cast_le.mpr (card_le_card hi)) hU
  have ht' : (T.card:ℝ) ≤ 2*X^10080 :=
    le_trans (Nat.cast_le.mpr (card_le_card ht)) hS
  have hsize := inv_size hX hb' hy' hs' hr' hi' ht'
  have hpos : 0 ≤ hits 2 U y z := hits_nonneg _ _ _ _
  refine le_trans ?_ ((bilinear_energy I T f g p v hp hv).trans
    (mul_le_mul (mul_le_mul hsize hf (energy_nonneg _ _ _) (by positivity))
      hg (energy_nonneg _ _ _) (by positivity)))
  apply le_of_eq
  have hcast : ‖((X^160 : ℝ) : ℂ)‖ = X^160 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [← hcast, ← norm_mul, mul_sum]
  refine congrArg (fun c : ℂ => ‖c‖ ^ 16) ?_
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t h => ?_
  rw [inv_pair _ _ _ _ _ _ _ (htc t h)]
  change _ = p u * (((X^160 : ℝ) : ℂ) * w t) * ZMod.stdAddChar (f u * g t)
  rw [← mul_assoc, mul_left_comm _ (p u)]

end Slope
end
