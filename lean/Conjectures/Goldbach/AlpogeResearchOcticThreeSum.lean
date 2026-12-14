import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.OctSequence

/-!
A uniform bound on primitive sums of three powers.

Apply the four-coordinate height estimate with coefficient two. Primitivity
gives height k log d, while the radical is at most 4 log d. Thus all points
with large height lie on one fixed plane equation.

Pass to a nonprincipal ultrafilter along a putative unbounded sequence.
On a fixed exponent subsequence take the ratios of the bases. Otherwise
take the ratios of their powers. These generate a curve function field,
and finite generation of the ideal of relations gives specializations to
the rational points. In the growing exponent case at least three points
of the curve lie over the boundary. The curve estimate then works with
a fixed coefficient since k tends to infinity.

For fixed k, a curve of genus zero or one would carry a nonzero regular
derivation. Dividing the Wronskian of the three powers by the product
of the three bases to power k−2 yields a regular function. It vanishes
at a pole by the strict inequality 4(k−2) > 3k. The two-column argument
then forces cancellation. Hence the curve estimate applies with arbitrarily
small positive coefficient, also contradicting the unbounded heights.

The numbered modules adapt results of OpenAI/math on heights and function
fields. The Oct modules develop the argument above.
-/

theorem Conjectures.Goldbach.AlpogeResearchOcticThreeSum : (by
  classical
  exact
    ∃ B : ℕ, ∀ k a b c d : ℕ, 9 ≤ k → 0<a → 0<b → 0<c → 0<d →
      Nat.gcd (Nat.gcd a b) (Nat.gcd c d)=1 → a^k+b^k+c^k=d^k → d^k ≤ B) := by
  obtain ⟨B,hB⟩ := Goldbach.Octic.bound
  refine ⟨B, ?_⟩
  intro k a b c d hk ha hb hc hd prim eq
  exact hB ⟨k,a,b,c,d,hk,ha,hb,hc,hd,prim,eq⟩
