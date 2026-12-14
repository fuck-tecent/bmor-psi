import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ClosePairNat
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PhaseCheckGain
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Tally

/-!
# One ordinate in a dyadic gain certificate

Use the same zero for the phase and for its contribution to the tally.
The interval in the conclusion is computed from the fine numerator alone.
-/

namespace CesOsc

def singleCheck (k T m l R L : ℕ) : Bool :=
  phaseCheck k T m l R && gainCheck (Nat.shiftRight m (k - 40)) R L

theorem tally_of_single (hRH : RiemannHypothesis) {k T m l R L : ℕ}
    (h : singleCheck k T m l R L = true)
    (hs : ‖ZetaApprox.eta (rho ((m : ℝ) / Fixed.S k))‖ ≤ (2 : ℝ)^320 / Fixed.S k)
    (hl : 1 / (2 : ℝ)^65 ≤ ‖ZetaApprox.eta (rho ((lowHeight k m : ℝ) / Fixed.S 512))‖) :
    Tally T ((m >>> (k - 20)) - 1) ((m >>> (k - 20)) + 2) L := by
  simp only [singleCheck, Bool.and_eq_true] at h
  obtain ⟨hk, _, _, hm, hm', _⟩ := phaseCheckAt_iff.mp h.1
  obtain ⟨v, hv, hz⟩ := close_pair_nat hRH hk hm hm' hs hl
  exact Tally.single_of_close hk hm hv hz (phaseCheck_gain h.1 h.2 hv)

end CesOsc
