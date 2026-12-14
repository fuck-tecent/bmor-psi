import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.Fees
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.FeeStop
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.FeeBound
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.RawMain

/-! Deduct the normalized cost of all first rejected sets in one fixed cell.
The loss identity and measure conversion adapt the BB team's solution of
#3110, PortWangSieveSbbSameBandPairLowerPremise.FeePriceSum, using the
Wang2 team's mass identity from WeakChenLi2026S2SieveLower.CutMass. -/

open Finset Filter WangSieve Dyadic2k.RI Wang2 Wang2.Cut
open scoped Classical
noncomputable section
namespace PM

theorem Fee.loss_eq (c : Cell) (k N : ℕ) (η : ℝ) :
    (oddTotientMass (c.level N) (rosserArithmeticWeight (band η (9/100) N) (c.level N) false) -
      oddTotientMass (c.level N) (Sort.outer c.pass false k (c.level N) (band η (9/100) N))) *
        densityLimit (9/100) / rosserDensityProduct (band η (9/100) N) =
      ∑ F ∈ stops c k N η, BB.Fee.rawFee N η c.d F := by
  let P := band η (9/100) N
  have h : oddTotientMass (c.level N) (rosserArithmeticWeight P (c.level N) false) -
      oddTotientMass (c.level N) (Sort.outer c.pass false k (c.level N) P) =
      ∑ F ∈ stops c k N η, lost P (c.level N) F :=
    mass_eq (Sort.allow k c.pass) P (c.level N) (fun _ hp => band_info hp)
  rw [h,sum_mul,sum_div]
  rfl

namespace Cell

theorem raw_lower {c : Cell} (hc : c.Valid) (ho : c.feeOK) (hu : 0.18 ≤ c.u) :
    c.RawLower (rate c.u - c.fee) := by
  obtain ⟨N₀,hn⟩ := eventually_atTop.mp ((raw_main hc hu).and Tail.measure_band)
  filter_upwards [Fee.stopped_bad hc ho, eventually_ge_atTop (2*N₀)] with k hb hk
  intro N hN hl ht η hη
  have hn' : N₀ ≤ N := by have := Nat.lt_two_pow_self (n:=k); omega
  obtain ⟨hm,hμ⟩ := hn N hn'
  have h := hμ le_rfl (Subset.rfl : band η (9/100) N ⊆ _)
  have hd : BB.Fee.Distribution (band η (9/100) N)
      (fun p => Real.log p / Real.log N) phiWeight := ⟨h.nn,h.moment⟩
  have hf := Fee.total hc hd (hb N hN hl ht η hη)
  rw [← Fee.loss_eq, div_le_iff₀ (BB.Fee.product_pos η N)] at hf
  linarith only [hm η,hf]

end Cell
end PM
end
