import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabCertSoundness.Certificates.Types
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabCertSoundness.Certificates.Data
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabCertSoundness.Certificates.Soundness

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabCertSoundness :
    ∀ (X_lo X_hi z y main_num err_num net_num den : ℕ), (decide (X_lo < X_hi) && decide (2 ≤ z) && decide (z
        ≤ y) && decide (X_hi ≤ y ^ 4) && decide (X_hi ≤ z * y ^ 3) && decide (0 < den) && decide (0 < net_num) && decide (net_num + err_num
        ≤ main_num)) = true → X_lo < X_hi ∧ 2 ≤ z ∧ z ≤ y ∧ X_hi ≤ y ^ 4 ∧ X_hi ≤ z * y ^ 3 ∧ 0 < (net_num : ℚ) / (den : ℚ)
    ∧ (net_num : ℚ) / (den : ℚ) ≤ (main_num : ℚ) / (den : ℚ) - (err_num : ℚ) / (den : ℚ) :=
  fun X_lo X_hi z y main_num err_num net_num den h =>
    BuchstabSwitching.SlabCert.valid_sound (c := { X_lo := X_lo, X_hi := X_hi, z := z, y := y, main_num := main_num, err_num := err_num, net_num := net_num, den := den }) h
