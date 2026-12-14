import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrick

/- BrickAuxBrickMidAction -/
section

/-!
The packet estimate needs only the expansion at the selected factor's
logarithmic size. Adapted from BB.Blocks.medium_save in HBMedium and
BB.Pack.medium in PackMedium of PortWangSieveSbbSameBandPairLowerPremise.
The underlying estimates follow the goldbach-proofs contributors'
WeakChenLi2026S2SieveLower.MediumFactors (64cc7901a8629e7d3865e45143b165b6924d9e6c)
and logtrusoul's RoughSemiprimeJointTenth.MediumFactors
(535756d182695a46dcc52db63def774131db933d), Apache-2.0.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter
open BB.Blocks
open Wang2.Pack (Weight save loss)
open scoped Classical
noncomputable section
namespace EXBrick.Brick

theorem mid_action (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L →
      ∀ (N : ℕ) (A B : Weight) (g : ℕ → ℂ), Short H L N A g →
      Cancel H (fee J a) g → Body H L B A →
      ∀ w : Weight, Wang2.Pack.Unit L w →
      BB.Pack.Expansion k J (r6Log H N) w ((1+(k:ℝ))^J) →
      |action H L w (A*B)| ≤ save H a := by
  filter_upwards [BB.Pack.packet_estimate BB.First.good J 2 (loss J (a+2)),
    Wang2.Pack.absorb J (a+2), budget (Wang2.Pack.Index J) (Wang2.Pack.pay J (a+2)),
    logs.eventually_ge_atTop 1000,Wang2.Pack.k_log,dyadic.eventually r6_large]
    with k hp hab hq hl hc hh H L h N A B g hs hg hb w hunit hw
  have : R6Large H := hh
  have h₁ : 1000 ≤ Real.log H := hl
  by_cases ha : Wang2.Pack.Active A
  · have hu := hq L N h A g hs hg
    have hv : ((Wang2.Pack.slabs k).card:ℝ) ≤ (Real.log H)^2 := by
      rw [Wang2.Pack.slabs,card_range]
      push_cast
      exact hc
    rw [slice_action h.high]
    refine sum_save _ _ (by linarith) hv fun i _ => ?_
    by_cases hv' : Wang2.Pack.Active (Wang2.Pack.slice i B)
    · have h' := body_slice hb i
      obtain ⟨M,hm⟩ := Body.rect h rfl h₁ hs h' (Wang2.Pack.slice_thin i B) ha hv'
      obtain ⟨M',hm',hsize,hfit⟩ := active_rect h₁ hs.lower hs.square hm ha hv'
        (Wang2.Pack.slice_thin i B) h'.live
      have ht : BB.Pack.Tested k L J (r6Log H N)
          (fun d => hbCentered L d (Wang2.Pack.slice i B * A)) (save H (loss J (a+2))) :=
        hp L h.even h.low h.high M' N (Wang2.Pack.slice i B) A hm'
          (fun n m hn hm => (h'.live n m hn hm).2.1) (fun n hn => (hs.support n hn).2)
          hsize hfit hu hs.mid
      exact (ht.transfer (save_nonneg _ _) hw hunit).trans hab
    exact inactive hv'
  exact inactive ha

end EXBrick.Brick
end

end
