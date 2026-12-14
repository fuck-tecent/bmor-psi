import Mathlib

-- Char2Chowla.Part17a.prod_primes_dvd_iff, CappuChira, revision 14025b63.
/-
MIT License

Copyright (c) 2026 CappuChira

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the 'Software'), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

theorem Conjectures.Goldbach.PortBinaryPolynomialPrimeProductDivisibility : (by
  classical
  exact
    ∀ (s : Finset (Polynomial (ZMod 2))) (M : Polynomial (ZMod 2)),
      (∀ P ∈ s, Prime P) →
      ((∏ P ∈ s, P) ∣ M ↔ ∀ P ∈ s, P ∣ M)) := by
  intro s M h
  constructor
  · intro hM P hP
    exact dvd_trans (Finset.dvd_prod_of_mem (fun x => x) hP) hM
  · intro hM
    refine Finset.prod_dvd_of_coprime (s := fun x => x) ?_ hM
    intro P hP Q hQ hne
    apply (h P hP).coprime_iff_not_dvd.mpr
    intro hd
    obtain ⟨u, hu⟩ :=
      ((h P hP).irreducible.dvd_irreducible_iff_associated (h Q hQ).irreducible).mp hd
    obtain ⟨r, hr, he⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hr1 : r = 1 := (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) r hr.ne_zero
    rw [← he, hr1, map_one, mul_one] at hu
    exact hne hu
