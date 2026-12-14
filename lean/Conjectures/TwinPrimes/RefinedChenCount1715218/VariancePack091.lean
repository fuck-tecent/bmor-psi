import Conjectures.TwinPrimes.RefinedChenCount1715218.VariancePack086
import Conjectures.TwinPrimes.RefinedChenCount1715218.PoissonPack085
import Conjectures.TwinPrimes.RefinedChenCount1715218.VariancePack089
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartVarianceRaw

noncomputable section
open Finset Filter Real ChenSwitch TwinSwitch.RChenDisp TwinSwitch.RChenETwo
open scoped Classical

namespace Chen1715.High

theorem variance_raw_pairs (A B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {M N Q R S E Z K : ℕ} {u : ℝ} {β : ℕ → ℂ} {F : ℕ → ℝ},
      Geometry.Physical H M N Q R S → 0 < E → (E:ℝ) ≤ (H:ℝ)^(1/10^9:ℝ) →
      (H:ℝ)^δ*baseModulus Q R S/M ≤ ((Z+1:ℕ):ℝ) →
      ColumnWeight H R S B u β → ShortWeight H N K F →
      (∀ e ∈ aux E, ‖Li.rawE (shortWeight N F) (supportedWeight (bulkT R S) e β)
        e M N Q R S Z (-3*(M:ℝ))‖ ≤ (N:ℝ)^2/(Q*E*log H^A)) →
      (∑ e ∈ aux E, ‖weightedPairs N Q (bulkT R S) β F e (pairCount M) -
        weightedPairs N Q (bulkT R S) β F e (fun q t u _ _ => jointZero M q t u)‖) ≤
        2*((M:ℝ)*N^2/(Q*log H^A)) := by
  obtain ⟨_,hp⟩ := eventually_weightedPairs_poisson_error A (B+8) hδ
  filter_upwards [eventually_gt_atTop (1:ℕ),
    tendsto_natCast_atTop_atTop.eventually hp] with H hH hp
  intro M N Q R S E Z K u β F h hE he hZ hb hf hr
  have hx : (1:ℝ) < H := by exact_mod_cast hH
  have hl := Real.log_pos hx
  have htwo (n : ℕ) (hn : n ≤ H) : (n:ℝ) ≤ 2*(H:ℝ) :=
    (Nat.cast_le.mpr hn).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  obtain ⟨hf',hb'⟩ := variance_weights h hb hf
  refine variance_pairs_of_raw hl.le hE ?_ hr
  refine variance_cutoff_sum h he hE hl fun e _ => ?_
  exact hp (e := e) (Subset.refl (bulkT R S)) β F h.mPos h.rPos h.sPos
    (htwo N h.nLe) (htwo Q h.qLe) (htwo R h.rLe) (htwo S h.sLe) hZ hf' hb'

end Chen1715.High
end

end PartVarianceRaw

section PartVarianceFinal

noncomputable section
open Finset Filter Real ChenSwitch TwinSwitch.RChenDisp TwinSwitch.RChenETwo
open Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Chen1715.High

theorem variance_of_raw (A B : ℕ) {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ H : ℕ in atTop,
      ∀ M N Q R S E Z : ℕ, Geometry.Physical H M N Q R S →
      M*N ≤ H → 0 < E → (E:ℝ) ≤ (H:ℝ)^(1/10^9:ℝ) →
      (H:ℝ)^δ*baseModulus Q R S/M ≤ ((Z+1:ℕ):ℝ) →
      ∀ (β : ℕ → ℂ) (F : ℕ → ℝ), ColumnWeight H R S B u β → ShortWeight H N K F →
      R4BDHAt H N 12 1 (A+1+2*2^B+1) (1/(2*10^7):ℝ) (fun n => (F n:ℂ)) →
      (∀ e ∈ aux E, ‖Li.rawE (shortWeight N F) (supportedWeight (bulkT R S) e β)
        e M N Q R S Z (-3*(M:ℝ))‖ ≤ (N:ℝ)^2/(Q*E*log H^(A+1))) →
      (∑ e ∈ aux E, smoothVariance M N Q (bulkT R S) β F e) ≤ (M:ℝ)*N^2/(Q*log H^A) := by
  obtain ⟨K₀,hpairs⟩ := variance_of_pairs A B hu
  refine ⟨K₀,?_⟩
  intro K hK
  filter_upwards [hpairs K hK, variance_raw_pairs (A+1) B hδ] with H hp hr
  intro M N Q R S E Z h hMN hE he hZ β F hb hf hBD hraw
  exact hp M N Q R S E h hMN hE he β F hb hf hBD (hr h hE he hZ hb hf hraw)

end Chen1715.High
end

end PartVarianceFinal
