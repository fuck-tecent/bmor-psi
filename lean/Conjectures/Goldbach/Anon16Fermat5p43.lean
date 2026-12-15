import Conjectures.Goldbach.Anon16Fermat5p43.CClose
import Conjectures.Goldbach.Anon16Fermat5p43.CTables
import Conjectures.Goldbach.Anon16Fermat5p43.LConclusion
import Conjectures.Goldbach.Anon16Fermat5p43.UPrimary
import Conjectures.Goldbach.Anon16Fermat5p43.RPId

/- Signature (5,5,43).
   The unramified branch uses the degree-43 descent of the exponent-29
   proof, with new norm certificates and dyadic unit witnesses.
   In the ramified branch we follow the Lucas descent of the exponent-13
   and exponent-17 proofs, using the real field of conductor 43.
   We use inverse pairs of Hecke characters to prove class number one.
   The curve and ideal arguments build on bangbangcow's exponent-11 proof.
   See also M. Stoll, arXiv:1506.04286, Theorem 8.8. -/

theorem Conjectures.Goldbach.Anon16Fermat5p43 : (by
  classical
  exact
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^43) := by
  exact Fermat543.from_C43_and_branch
    (fun u v h => Fermat543.C43.unramified Fermat543.CPack.allRows u (v/5)
      (by linear_combination h / 5))
    (F543Real.noRamified ⟨F543Real.pid, F543Real.primary, F543Real.Digits.rational_pow⟩)
