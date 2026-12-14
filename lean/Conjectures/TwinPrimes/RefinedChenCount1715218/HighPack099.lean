import Conjectures.TwinPrimes.RefinedChenCount1715218.VariancePack091
import Conjectures.TwinPrimes.RefinedChenCount1715218.CrossPack075
import Conjectures.TwinPrimes.RefinedChenCount1715218.PoissonPack085
import Conjectures.TwinPrimes.RefinedChenCount1715218.GeometryPack059
import Conjectures.TwinPrimes.RefinedChenCount1715218.LirawPack079
import Conjectures.TwinPrimes.RefinedChenCount1715218.LiPack097
import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack084
import Conjectures.TwinPrimes.RefinedChenCount1715218.PascadiPack090
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section ReboundPrimePack092

noncomputable section
open Finset Filter Real ChenSwitch TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Chen1715.Li

private theorem cutoff_lower (H M Q R S : ℕ) :
    (H:ℝ)^(1/10^10:ℝ)*baseModulus Q R S/M ≤ ((frequencyCutoff H M Q R S+1:ℕ):ℝ) := by
  unfold frequencyCutoff smoothY baseModulus
  push_cast
  convert (Nat.lt_floor_add_one ((H:ℝ)^(1/10^10:ℝ)*(Q:ℝ)*((R:ℝ)*S)^2/M)).le using 1
  ring

set_option maxHeartbeats 800000 in
theorem eventually_auxiliaryScale_lower :
    ∀ᶠ H : ℕ in atTop, (H:ℝ)^(1/10^10:ℝ) ≤ (auxiliaryScale H:ℝ) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),
    ((tendsto_rpow_atTop (show (0:ℝ) < 5/10^10 by norm_num)).comp hn).eventually_ge_atTop 2]
    with H hH hLarge
  have hx : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hp : 1 ≤ (H:ℝ)^(1/10^10:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hG : (2:ℝ)*(H:ℝ)^(1/10^10:ℝ) ≤ (H:ℝ)^(6/10^10:ℝ) := by
    change 2 ≤ (H:ℝ)^(5/10^10:ℝ) at hLarge
    calc
      _ ≤ (H:ℝ)^(5/10^10:ℝ)*(H:ℝ)^(1/10^10:ℝ) :=
        mul_le_mul_of_nonneg_right hLarge (by positivity)
      _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hx)]; congr 1; norm_num
  have hf := Nat.lt_floor_add_one ((H:ℝ)^(6/10^10:ℝ))
  change (H:ℝ)^(6/10^10:ℝ) < (auxiliaryScale H:ℝ) + 1 at hf
  linarith

private theorem actual_shortWeight {H P M N : ℕ} {B F : ℕ → ℝ}
    (h : R4Physical H P M N B F) : High.shortWeight N F = fun n => (F n:ℂ) := by
  funext n
  by_cases hn : n ∈ Ioc N (2*N)
  · simp [High.shortWeight,hn]
  · have hz : F n = 0 := not_not.mp (fun hh => hn (h.right n hh))
    simp [High.shortWeight,hn,hz]

set_option maxHeartbeats 1000000 in
 
theorem eventually_variance (hspec : SpectralInput) (P A J : ℕ) {u : ℝ}
    (hu : 0 < u) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ H : ℕ in atTop,
      ∀ {M N Q R S : ℕ} {B F : ℕ → ℝ} {q r s : ℝ},
        let t := log N/log H
        R4Physical H P M N B F → Geometry.Physical H M N Q R S →
        Weight.Shape t q r s →
        s ≤ 1-2*t →
        t/2+q/2+4*(r+s)-s/2+1/10^8 ≤ 1 →
        t+q/2+(5/2)*(r+s)-s/4+1/10^8 ≤ 1 →
        (Q:ℝ) ≤ (H:ℝ)^q → (R:ℝ) ≤ (H:ℝ)^r → (S:ℝ) ≤ (H:ℝ)^s →
        ∀ b c : ℕ → ℂ,
          (∀ n, ‖b n‖ ≤ (n.divisors.card:ℝ)^J) →
          (∀ n, ‖c n‖ ≤ (n.divisors.card:ℝ)^J) →
          (∀ n, b n ≠ 0 → Odd n) → (∀ n, c n ≠ 0 → Odd n) →
          High.ColumnWeight H R S (2*J+1) u (Geometry.merged R S b c) →
          High.ShortWeight H N K F →
          R4BDHAt H N 12 1 (A+1+2*2^(2*J+1)+1) (1/(2*10^7):ℝ) (fun n => (F n:ℂ)) →
          (∑ e ∈ High.aux (auxiliaryScale H), High.smoothVariance M N Q (bulkT R S)
            (Geometry.merged R S b c) F e) ≤ (M:ℝ)*N^2/(Q*log H^A) := by
  obtain ⟨K₀,hV⟩ := High.variance_of_raw A (2*J+1) hu (by norm_num : (0:ℝ) < 1/10^10)
  refine ⟨K₀,?_⟩
  intro K hK
  filter_upwards [hV K hK, eventually_physical_rawE_budget hspec P (A+1) J,
    eventually_auxiliaryScale_bounds] with H hvar hraw haux
  intro M N Q R S B F q r s t hrect hgeom hshape hS h8 h5 hQ hR hS' b c hb hc hbo hco hcol hF hBD
  have hE : 0 < auxiliaryScale H := zero_lt_one.trans haux.1
  refine hvar M N Q R S (auxiliaryScale H) (frequencyCutoff H M Q R S) hgeom hrect.upper
    hE haux.2.1 (cutoff_lower _ _ _ _ _) (Geometry.merged R S b c) F hcol hF hBD ?_
  intro e he
  rw [actual_shortWeight hrect, Geometry.merged, High.supported_splitWeight _ _ _ _
    (fun r s hrs => by
      by_contra! h
      exact hrs ((hbo _ (mul_ne_zero_iff.mp h).1).mul (hco _ (mul_ne_zero_iff.mp h).2)))]
  apply hraw hrect hshape hS h8 h5 hgeom.qPos hgeom.rPos hgeom.sPos hQ hR hS' hgeom.high e he
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M)]
    norm_num
    linarith only [Nat.cast_nonneg (α := ℝ) M]
  · intro r hr s hs
    split_ifs
    · rw [norm_mul,mul_pow]
      exact mul_le_mul (hb r) (hc s) (norm_nonneg _) (by positivity)
    · simp; positivity
  · intro r _ s _ h
    exact ite_eq_right h

end Chen1715.Li
end

end ReboundPrimePack092

section ReboundLirawPack098

namespace Chen1715.Li

 
theorem spectralInput : SpectralInput :=
  spectralInput_of_classical (fun row => row.physical_classical_bound_M0)

end Chen1715.Li

end ReboundLirawPack098

section ReboundHighPack099

noncomputable section
open Filter Finset Real TwinSwitch.RChenDisp Goldbach.Dyadic2k.HighModulus
namespace Chen1715

open High Weight

set_option maxHeartbeats 1600000 in
theorem refined_typeII {u : ℝ} (hu : 0 < u) : Prime.TypeII (Weight.highAdmissible u) := by
  apply typeII_of_highRectangle
  apply highRectangle_of_exact
  intro P A
  let J := rank u + 2
  let D := 2*J+1
  let L := varPower A J
  have hu' := half_pos hu
  obtain ⟨K₁,h₁⟩ := High.variance_of_pairs L D hu'
  obtain ⟨K₂,h₂⟩ := Li.eventually_variance Li.spectralInput P L J hu'
  let K := max K₁ K₂
  refine ⟨_,bdh_available582 LFunction_eq_zero_re (L+1+2*2^D+1)
    (by norm_num : (0:ℝ) < 1/(2*10^7)),?_⟩
  filter_upwards [h₁ K (le_max_left ..), h₂ K (le_max_right ..),
    sharp_physical P A J D K hu', eventually_shortWeight_of_physical K,
    Pascadi.eventually_pascadi_dyadic_pairs P (L+1) J K,
    Li.eventually_auxiliaryScale_bounds, Li.eventually_auxiliaryScale_lower,
    eventually_ge_atTop (1:ℕ)] with H hpv hlv hcs hshort hpas haux hlo hH
  intro M N B F hrect hbdh q r s hshape i j k hp hq hr hs a b c ha hb hc _ hb' hc' hcol
  have hF := hshort P M N B F hrect
  rcases hshape.branch with h | h
  · have hOne : (↑(1:ℕ):ℝ) ≤ (H:ℝ)^(1/10^9:ℝ) := by
      rw [Nat.cast_one]
      exact one_le_rpow (by exact_mod_cast hH) (by norm_num)
    have hpair := hpas hp hrect h.1 h.2.1 h.2.2 hq hr hs hb hc hb' hc' hcol
    have hv := hpv M N _ _ _ 1 hp hrect.upper one_pos hOne _ F hcol hF hbdh hpair
    exact hcs hrect hp one_pos hOne (Or.inl rfl) ha hcol hF hv
  · have hv := hlv hrect hp hshape h.1 h.2.1 h.2.2 hq hr hs b c hb hc
      (fun n hn => (hb' n hn).2.2) (fun n hn => (hc' n hn).2.2) hcol hF hbdh
    exact hcs hrect hp (zero_lt_one.trans haux.1) haux.2.1 (Or.inr hlo) ha hcol hF hv

end Chen1715
end

end ReboundHighPack099
