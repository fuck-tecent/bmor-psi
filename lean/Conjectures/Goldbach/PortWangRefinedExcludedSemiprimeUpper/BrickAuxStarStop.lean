import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStar
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxFeePrice
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutStopCore

/- BrickAuxStarStop -/
section

/-!
Adapted from the Goldbach-Proofs contributors, WeakChenLi2026S2SieveLower
modules CutStopCore, CutStop and FeeStop (Apache-2.0). The dyadic labels
are from RoughSemiprimeJointTenth/RosserAllocation.lean, Goldbach-Proofs
535756d182695a46dcc52db63def774131db933d. Here the lower endpoint of the
prime band bounds the number of rounding errors.
-/

open Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace EXBrick.Star
open High
open Wang2.Sort (bin)

theorem stop {η : ℝ} (hη : 0 < η) (hη' : η < 1/10^10) :
    ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L → ∀ F ∈ stops k L η pass,
      Bad (ps η L) (bin k) phiWeight
        (fun s => Cut.lost (ps η L) (level L) s * densityLimit z /
          rosserDensityProduct (ps η L)) F := by
  filter_upwards [eventually_on_block lost_price, eventually_ge_atTop 1000000,
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (100000/η))]
    with k hfee hk hkη L hs F hstop
  have hL : 2 ≤ L := le_trans (by decide) hs.big
  have hL' : (1:ℝ) < L := by exact_mod_cast hL
  have hk' : 0 < k := by omega
  have hsub : F ⊆ ps η L := mem_powerset.mp (mem_filter.mp hstop).1
  have hf := (mem_filter.mp hstop).2
  let p := F.min' hf.nonempty
  let t := bin k p
  let Δ := 0.5949 - (∑ q ∈ F, bin k q) - 2*t
  let x := Real.log p / Real.log L
  let A := θ - (∑ q ∈ F, Real.log q / Real.log L) - 2*x
  have hp : p ∈ F := min'_mem _ _
  have hmin (q : ℕ) (hq : q ∈ F) : t ≤ bin k q :=
    JointTenth.Sort.bin_mono k (min'_le F q hq)
  have hbad : ¬pass (F.val.map (bin k)) := hf.bad
  unfold pass at hbad
  push Not at hbad
  obtain ⟨u,hu,humin,hu',hfit⟩ := hbad
  have hut : u = t := by
    refine le_antisymm (humin _ (Multiset.mem_map.mpr ⟨p,mem_def.mp hp,rfl⟩)) ?_
    obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hu
    exact hmin q (mem_def.mpr hq)
  rw [hut] at hu' hfit
  have hsmall : Δ < 1.5*t-0.05691 := hu'
  have hA : 0 ≤ A := stop_gap_nonneg hL hstop hf.nonempty
  have hlow (q : ℕ) (hq : q ∈ F) : η ≤ Real.log q / Real.log L := by
    rw [le_div_iff₀ (Real.log_pos hL'), ← Real.log_rpow (zero_lt_one.trans hL')]
    exact Real.log_le_log (by positivity) (band_mem.mp (hsub hq)).2.2.2.1.le
  have hcard : ((F.card:ℝ)+2) * (1/(k:ℝ)) ≤ 1/100000 := by
    have hsum := sum_le_sum hlow
    rw [sum_const, nsmul_eq_mul] at hsum
    have hmul := (div_le_iff₀ hη).mp hkη
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    apply le_of_mul_le_mul_right _ hη
    unfold A x θ at hA
    linarith only [hA,hsum,hlow p hp,hmul]
  have hb (q : ℕ) (hq : q ∈ F) : bin k q - Real.log q / Real.log L ≤ 1/(k:ℝ) := by
    refine (abs_le.mp (Wang2.Tail.bin_close hk' hL hs.low hs.high
      (band_gt (hsub hq)).1.pos ?_)).2
    exact (band_mem.mp (hsub hq)).2.2.2.2.trans
      ((Real.rpow_le_rpow_of_exponent_le hL'.le (by norm_num [z] : z ≤ 201/1000)).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hs.high) (by norm_num)))
  have hle : A ≤ Δ := by
    have hsum := sum_le_sum hb
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
    unfold A x Δ t θ
    linarith only [hsum,hcard,hb p hp]
  have hd := hA.trans hle
  have ht : 0.01 ≤ t := by linarith only [hd,hsmall]
  refine ⟨hsub,hf.odd,p,hp,hmin,hd,hsmall,hfit,?_⟩
  have hclose : t ≤ x + 1/1000000 := by
    have h' : 1/(k:ℝ) ≤ 1/1000000 := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast hk
    exact sub_le_iff_le_add'.mp ((hb p hp).trans h')
  have hx : 0.01 ≤ x := by linarith only [hd,hsmall,hclose]
  have hpos : 0 < rosserDensityProduct (ps η L) := by
    apply prod_pos
    intro q hq
    have hq' : (2 : ℝ) < q := by exact_mod_cast (band_gt hq).2
    exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (q:ℝ)-1)).mpr (by linarith))
  have hw : 0 ≤ ∏ q ∈ F, 1 / ((q:ℝ)-1) :=
    prod_nonneg (fun q hq => (phiWeight_bounds (band_gt (hsub hq)).2).1)
  rw [div_le_iff₀ hpos, mul_comm _ (rosserDensityProduct _)]
  exact (hfee L hs.low hη'.le hstop hf.nonempty hx).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Wang2.Cut.price_round hx ht hclose hA hle) hw) hpos.le)

end EXBrick.Star
end

end
