import Mathlib
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrbitHead
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.JointCubic

/-! Short-shift estimates adapted from BlueLinnikSubpowerTripleVariance.OrbitControl
(Goldbach-Proofs, d602db3e9). -/

/- AliasTailDefs -/
section

/-! Positive arithmetic weights for the tail of the binary orbit spectrum. -/

noncomputable section
namespace GBLin.Alias
open Finset

def tailOrder (q : ℕ) : ℕ := orderOf (2 : ZMod q)

def tailWeight (q : ℕ) : ℝ := (q : ℝ) / (q.totient : ℝ)^2

def tailMoment (q j : ℕ) : ℝ := AliasPack.prim q j / (q.totient : ℝ)^2

def tailLambda (q : ℕ) : ℝ :=
  if tailOrder q ≤ 150000 then 1 else (150000 / (tailOrder q : ℝ)) ^ (1/4 : ℝ) / 2

def tailKnown (q : ℕ) : Prop := ∀ p ∈ q.primeFactors, p ≤ 30000000

theorem tailWeight_nonneg (q : ℕ) : 0 ≤ tailWeight q := by
  unfold tailWeight
  positivity

theorem tailMoment_nonneg (q j : ℕ) : 0 ≤ tailMoment q j :=
  div_nonneg (AliasPack.prim_nonneg _ _) (sq_nonneg _)

theorem tailLambda_pos (q : ℕ) : 0 < tailLambda q := by
  unfold tailLambda
  split_ifs with h
  · exact zero_lt_one
  have ht : 0 < tailOrder q := by omega
  positivity

theorem tailOrder_dvd {d q : ℕ} (hdq : d ∣ q) : tailOrder d ∣ tailOrder q := by
  apply orderOf_dvd_of_pow_eq_one
  have h := congrArg (ZMod.castHom hdq (ZMod d)) (pow_orderOf_eq_one (2 : ZMod q))
  simpa only [tailOrder, map_pow, map_ofNat, map_one] using h

theorem tailOrder_pos {q : ℕ} (ho : Odd q) : 0 < tailOrder q := by
  let : NeZero q := ⟨ho.pos.ne'⟩
  have hp := orderOf_pos (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr ho))
  rw [← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at hp
  exact hp

end GBLin.Alias

end

end
