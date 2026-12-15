import Conjectures.Goldbach.Anon16Fermat5p19.Cluster026
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster047
import Conjectures.Goldbach.Anon16Fermat5p19.EulerClass
import Conjectures.Goldbach.Anon16Fermat5p19.PrimeBridge

/-!
Unconditional primitive (5,5,19) exclusion. For the two curve reductions, see
Dahmen–Siksek, arXiv:1309.4030, and Stoll, arXiv:1506.04286. The odd class group
step uses a strip argument with an explicit Fejér cutoff, inspired by
Belabas–Diaz y Diaz–Friedman, Small generators of the ideal class group, §5.
-/

open F519Half.COverlap F519Half.CLocalTwo Fermat519.NormCert
local instance : Fact (Irreducible c19f) := ⟨F519C19.irreducible_twisted⟩

theorem Conjectures.Goldbach.Anon16Fermat5p19 : (by
  classical
  exact
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^19) :=
  by
    have hC : ClassOdd := by
      by_contra he
      obtain ⟨b,hb,_⟩ := pure_exists
      obtain ⟨pb,hd,hgen⟩ := basis_of_root cd hb
      obtain ⟨χ,hsmall,hsum,hu⟩ := Fermat519.Euler.class_upper pb hd b hgen hb he
      have hL := Fermat519.Euler.class_lower cd hb χ hsmall hsum
      linarith
    exact F519Half.from_c
      (fun u v hv => c19 hC (x := u) (y := v/5) (by linear_combination hv / 5))
