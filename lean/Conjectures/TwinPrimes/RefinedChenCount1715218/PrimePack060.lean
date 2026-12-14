import Conjectures.TwinPrimes.RefinedChenCount1715218.PrimePack042
import Conjectures.TwinPrimes.RefinedChenCount1715218.WeightPack031
import Conjectures.TwinPrimes.RefinedChenCount1715218.BdPack056
import Conjectures.TwinPrimes.RefinedChenCount1715218.ZeroPack057
import Conjectures.TwinPrimes.RefinedChenCount1715218.GeometryPack059
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

noncomputable section
open Finset Filter Real Goldbach.Dyadic2k.HighModulus TwinSwitch.RChenDisp
open Chen1715.High

namespace Chen1715.Weight

 
def HighRectangle (u : ℝ) : Prop :=
  ∀ P A : ℕ, ∃ Good : R4Condition, R4Available582 Good ∧
    ∀ᶠ k : ℕ in atTop, ∀ (M N : ℕ) (B F : ℕ → ℝ), R4Physical (2^k) P M N B F →
      Good (2^k) N F →
      HighTest (2^k) (log N/log ((2^k:ℕ):ℝ)) (u/2) (rank u+2)
        (fun n => (r4Rect (Prime.residue n) M N B F n:ℂ))
        (((2^k:ℕ):ℝ)/log ((2^k:ℕ):ℝ)^A)

 
theorem typeII_of_highRectangle {u : ℝ} (h : HighRectangle u) :
    Prime.TypeII (highAdmissible u) := by
  intro J P A
  obtain ⟨Good,hGood,hh⟩ := h P (A+((rank u+1)^2+1)+5)
  refine ⟨Good,hGood,?_⟩
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hp
  filter_upwards [hh,hp.eventually_ge_atTop 2,hlog.eventually_ge_atTop 1,
    hlog.eventually_ge_atTop ((rank u+1:ℕ)*(28*(2+(log 2)⁻¹)^3))]
    with k hk h₂ h₁ hL M N B F hphys hGF Q c hQ hmod hcap
  exact HighTest.abs_signed_saving hQ h₂ hL h₁ hphys.exponent.1 hphys.exponent.2
    (hk M N B F hphys hGF) hmod

 
theorem highRectangle_of_exact {u : ℝ}
    (h : ∀ P A : ℕ, ∃ Good : R4Condition, R4Available582 Good ∧
      ∀ᶠ H : ℕ in atTop, ∀ (M N : ℕ) (B F : ℕ → ℝ), R4Physical H P M N B F →
        Good H N F → ∀ {q r s : ℝ}, Shape (log N/log H) q r s →
        ∀ {i j k : ℕ}, Geometry.Physical H M N (2^i) (2^j) (2^k) →
        ((2^i:ℕ):ℝ) ≤ (H:ℝ)^q → ((2^j:ℕ):ℝ) ≤ (H:ℝ)^r → ((2^k:ℕ):ℝ) ≤ (H:ℝ)^s →
        ∀ a b c : ℕ → ℂ,
          (∀ n, ‖a n‖ ≤ (n.divisors.card:ℝ)^(rank u+2)) →
          (∀ n, ‖b n‖ ≤ (n.divisors.card:ℝ)^(rank u+2)) →
          (∀ n, ‖c n‖ ≤ (n.divisors.card:ℝ)^(rank u+2)) →
          (∀ n, a n ≠ 0 → dyadCut (cutoff H q) i n) →
          (∀ n, b n ≠ 0 → dyadCut (cutoff H r) j n) →
          (∀ n, c n ≠ 0 → dyadCut (cutoff H s) k n) →
          ColumnWeight H (2^j) (2^k) (2*(rank u+2)+1) (u/2) (Geometry.merged (2^j) (2^k) b c) →
          ‖exactColumn M N (sharpMods (2^i)) (bulkT (2^j) (2^k)) a
            (Geometry.merged (2^j) (2^k) b c) B F‖ ≤ (H:ℝ)/log H^A) : HighRectangle u := by
  intro P A
  obtain ⟨Good,hgood,hh⟩ := h P A
  refine ⟨Good,hgood,?_⟩
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hp.eventually hh, hp.eventually (Geometry.eventually_highTest_of_exact P)]
    with k hsharp htest
  intro M N B F hphys hGF
  apply htest hphys
  intro q r s hshape i j l hp hq hr hs a b c ha hb hc ha' hb' hc' hrough hcol
  exact hsharp M N B F hphys hGF hshape hp hq hr hs a b c ha hb hc ha' hb' hc' hcol

end Chen1715.Weight

namespace Chen1715.High

 
theorem eventually_shortWeight_of_physical (K : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ P M N : ℕ, ∀ B F : ℕ → ℝ, R4Physical H P M N B F → ShortWeight H N K F := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (abl_eventually_logPower_le_roughCutoff K (C := 1) (by norm_num))] with H hh P M N B F hp
  refine ⟨fun i _ => hp.shortWeight i, fun i _ hi p hpr hpd => ?_⟩
  by_contra! hn
  have hcap : (p:ℝ) ≤ ablRoughCutoff (H:ℝ) := hn.le.trans (by simpa only [one_mul] using hh)
  exact hp.rough i hi p (Nat.mem_primesLE.mpr ⟨Nat.le_floor hcap,hpr⟩) hpd

end Chen1715.High
end
