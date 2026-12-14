import Mathlib

/-
SPDX-License-Identifier: MIT
Formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/polynomial_maps/PolyMaps.lean
Adapted for Goldbach.

MIT License

Copyright (c) 2026 Mark Vladimir Prizmic

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ”Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ”AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace FueterPolyaExplicit

namespace Arithmetic.Deduction.RationalValues

def InjectiveFrom (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

end Arithmetic.Deduction.RationalValues

def Statement : Prop :=
  Arithmetic.Deduction.RationalValues.InjectiveFrom 421

end FueterPolyaExplicit



 

namespace FueterPolyaConjecture.Arithmetic.Deduction.RationalValues
def NoRatPairing : Prop := ∀ f : MvPolynomial (Fin 2) ℚ,
  ¬ Function.Bijective (fun p : ℚ × ℚ => MvPolynomial.eval ![p.1, p.2] f)
end FueterPolyaConjecture.Arithmetic.Deduction.RationalValues
namespace Mathoverflow21003


 
def Statement : Prop :=
    ∃ f : MvPolynomial (Fin 2) ℚ, Function.Bijective fun x ↦ f.eval x

end Mathoverflow21003

namespace PolynomialMapsFromAlpoge


 
lemma eval_comp_equiv (f : MvPolynomial (Fin 2) ℚ) :
    (fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) =
      (fun x : Fin 2 → ℚ => f.eval x) ∘ (finTwoArrowEquiv ℚ).symm := by
  funext z
  simp [finTwoArrowEquiv]



 
theorem not_mathoverflow_21003_of_noRatPairing
    (h : FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.NoRatPairing) :
    ¬ Mathoverflow21003.Statement := by
  rintro ⟨f, hf⟩
  apply h f
  rw [eval_comp_equiv]
  exact hf.comp (finTwoArrowEquiv ℚ).symm.bijective


 
theorem friedman_of_alpoge (h : FueterPolyaExplicit.Statement) :
    ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun x : Fin 2 → ℚ ↦ f.eval x := by
  set T := (fun x : ℕ => 2 ^ x)^[6] 421 with hT
  have hinj := h (2 * T + 1) ⟨T, by ring⟩ (by omega)
  refine ⟨MvPolynomial.X 0 ^ (2 * T + 1) + 3 * MvPolynomial.X 1 ^ (2 * T + 1), ?_⟩
  intro x y hxy
  have key : (x 0, x 1) = (y 0, y 1) := by
    apply hinj
    simpa using hxy
  simp only [Prod.mk.injEq] at key
  funext i
  fin_cases i
  · exact key.1
  · exact key.2


 
theorem zagier_type_injective (h : FueterPolyaExplicit.Statement) (n : ℕ) (hn : Odd n)
    (hbig : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n) :
    Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n :=
  h n hn hbig

end PolynomialMapsFromAlpoge
