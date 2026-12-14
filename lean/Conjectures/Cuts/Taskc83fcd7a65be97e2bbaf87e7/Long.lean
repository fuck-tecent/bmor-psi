import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.PeriodCert
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongGrid
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongAbel
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongBatch1
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongBatch2
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongBatch3
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongBatch4
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongBatch5
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongBatch6

/-!
For a small divisor we use the uniform and endpoint estimates of
`Taskdb224990207d55f40b279c8c.PeriodCert`.  The many larger divisors
require a smaller allowance.  Here the checked count starts at the
cut itself, and so a single discrepancy bounds both endpoint and
integral terms in Abel summation.
-/

noncomputable section
namespace QuadAP

open Finset PrimePowerAP PrimePowerAP.WheelCertificate PrimePowerAP.Long PrimePowerAP.LogShort
open scoped ArithmeticFunction.Moebius

private theorem globalEstimate {q : ℕ} (hm : Even4AP.Good q) :
    ∀ r < q, r.Coprime q → ∃ O E E₀ : ℝ,
      0 ≤ E₀ ∧ E₀ ≤ E ∧ 4 * E + 2 * E₀ ≤ 1500 ∧
      |(Density.count q wheel r Words.cap : ℝ) - Rank.rho q * Words.cap - O| ≤ E₀ ∧
      ∀ t : ℝ, 0 ≤ t → |(Density.count q wheel r t : ℝ) - Rank.rho q * t - O| ≤ E := by
  intro r hr hc
  have ep := Even4AP.endpoint hm r hr hc
  have all := Even4AP.uniform_bounds q hm r hr hc
  have he := (abs_nonneg _).trans ep
  have hb : Even4AP.endpointError q ≤ Even4AP.uniform q := by
    have h : 0 < Rank.denominator q ∧ 0 < Even4AP.uniformDen q ∧
        Even4AP.errNum q * Even4AP.uniformDen q ≤ Even4AP.uniformNum q * Rank.denominator q := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    rw [Even4AP.endpointError,Even4AP.uniform,div_le_div_iff₀ (by exact_mod_cast h.1)
      (by exact_mod_cast h.2.1)]
    exact_mod_cast h.2.2
  have cap : Even4AP.allowance q ≤ 500 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have cap' : (Even4AP.allowance q:ℝ) ≤ 500 := by exact_mod_cast cap
  refine ⟨0,Even4AP.uniform q,Even4AP.endpointError q,he,hb,?_,?_,?_⟩
  · linarith only [he,cap',Even4AP.allowance_covers hm]
  · simpa only [Words.cap, Nat.cast_ofNat, sub_zero] using ep
  · simpa only [sub_zero] using all

private theorem finiteEstimate {q : ℕ} (hm : Even4AP.Good q) :
    ∀ r < q, r.Coprime q → ∀ t : ℝ, (Words.cap:ℝ) ≤ t → t * Words.cutoff q ≤ Words.top →
      |(Density.count q wheel r t : ℝ) - Density.count q wheel r Words.cap -
        Rank.rho q * (t - Words.cap)| ≤ (Words.level q:ℝ) + 17 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Words.shift (P:=Words.plan12) (by decide +kernel) Words.cert12
  · exact Words.shift (P:=Words.plan20) (by decide +kernel) Words.cert20
  · exact Words.shift (P:=Words.plan24) (by decide +kernel) Words.cert24
  · exact Words.shift (P:=Words.plan28) (by decide +kernel) Words.cert28
  · exact Words.shift (P:=Words.plan36) (by decide +kernel) Words.cert36
  · exact Words.shift (P:=Words.plan40) (by decide +kernel) Words.cert40
  · exact Words.shift (P:=Words.plan44) (by decide +kernel) Words.cert44
  · exact Words.shift (P:=Words.plan48) (by decide +kernel) Words.cert48
  · exact Words.shift (P:=Words.plan52) (by decide +kernel) Words.cert52
  · exact Words.shift (P:=Words.plan56) (by decide +kernel) Words.cert56
  · exact Words.shift (P:=Words.plan60) (by decide +kernel) Words.cert60
  · exact Words.shift (P:=Words.plan68) (by decide +kernel) Words.cert68
  · exact Words.shift (P:=Words.plan72) (by decide +kernel) Words.cert72
  · exact Words.shift (P:=Words.plan76) (by decide +kernel) Words.cert76
  · exact Words.shift (P:=Words.plan80) (by decide +kernel) Words.cert80
  · exact Words.shift (P:=Words.plan84) (by decide +kernel) Words.cert84
  · exact Words.shift (P:=Words.plan88) (by decide +kernel) Words.cert88
  · exact Words.shift (P:=Words.plan92) (by decide +kernel) Words.cert92
  · exact Words.shift (P:=Words.plan96) (by decide +kernel) Words.cert96
  · exact Words.shift (P:=Words.plan100) (by decide +kernel) Words.cert100
  · exact Words.shift (P:=Words.plan104) (by decide +kernel) Words.cert104

theorem long_bound {q a x : ℕ} (hm : Even4AP.Good q)
    (ha : a < q) (hc : a.Coprime q) (hl : 99900000000 ≤ x) (hu : x ≤ 1000999999999) :
    |(∑ n ∈ (range (x + 1)).filter (fun n => Nat.mod n q = a), long 1000000000 n) -
      Rank.rho q * ∑ d ∈ divs 1000000000 x, (μ d : ℝ) * mainTerm 1000000000 x d| ≤
      (((nonzeroDivs 1000000000 x).card : ℝ) * D q + K q) * Real.log x :=
  long_bound_of_shift hm ha hc hl hu (globalEstimate hm) (finiteEstimate hm)

end QuadAP
end
