import Mathlib
import Conjectures.Goldbach.FctNear.Cert23ff
import Conjectures.Goldbach.FctNear.Cert23tf
import Conjectures.Goldbach.FctNear.Cert23ft
import Conjectures.Goldbach.FctNear.Cert33ff0
import Conjectures.Goldbach.FctNear.Cert33ff1
import Conjectures.Goldbach.FctNear.Cert33ff2
import Conjectures.Goldbach.FctNear.Cert33tf0
import Conjectures.Goldbach.FctNear.Cert33tf1
import Conjectures.Goldbach.FctNear.Cert33tf2
import Conjectures.Goldbach.FctNear.Cert33ft0
import Conjectures.Goldbach.FctNear.Cert33ft1
import Conjectures.Goldbach.FctNear.Cert33ft2
import Conjectures.Goldbach.FctNear.Cert24ff0
import Conjectures.Goldbach.FctNear.Cert24ff1
import Conjectures.Goldbach.FctNear.Cert24ff2
import Conjectures.Goldbach.FctNear.Cert24tf0
import Conjectures.Goldbach.FctNear.Cert24tf1
import Conjectures.Goldbach.FctNear.Cert24tf2
import Conjectures.Goldbach.FctNear.Cert24ft0
import Conjectures.Goldbach.FctNear.Cert24ft1
import Conjectures.Goldbach.FctNear.Cert24ft2
import Conjectures.Goldbach.FctNear.Cert34ff0
import Conjectures.Goldbach.FctNear.Cert34ff1
import Conjectures.Goldbach.FctNear.Cert34ff2
import Conjectures.Goldbach.FctNear.Cert34tf0
import Conjectures.Goldbach.FctNear.Cert34tf1
import Conjectures.Goldbach.FctNear.Cert34tf2
import Conjectures.Goldbach.FctNear.Cert34ft0
import Conjectures.Goldbach.FctNear.Cert34ft1
import Conjectures.Goldbach.FctNear.Cert34ft2
import Conjectures.Goldbach.FctNear.Cert25ff
import Conjectures.Goldbach.FctNear.Cert25tf
import Conjectures.Goldbach.FctNear.Cert25ft
import Conjectures.Goldbach.FctNear.Cert35ff
import Conjectures.Goldbach.FctNear.Cert35tf
import Conjectures.Goldbach.FctNear.Cert35ft
import Conjectures.Goldbach.FctNear.Cert26ff
import Conjectures.Goldbach.FctNear.Cert26tf
import Conjectures.Goldbach.FctNear.Cert26ft
import Conjectures.Goldbach.FctNear.Cert36ff
import Conjectures.Goldbach.FctNear.Cert36tf
import Conjectures.Goldbach.FctNear.Cert36ft
import Conjectures.Goldbach.FctNear.Cert27ff
import Conjectures.Goldbach.FctNear.Cert27tf
import Conjectures.Goldbach.FctNear.Cert27ft
import Conjectures.Goldbach.FctNear.Cert37ff
import Conjectures.Goldbach.FctNear.Cert37tf
import Conjectures.Goldbach.FctNear.Cert37ft
import Conjectures.Goldbach.FctNear.Cert28ff
import Conjectures.Goldbach.FctNear.Cert28tf
import Conjectures.Goldbach.FctNear.Cert28ft
import Conjectures.Goldbach.FctNear.Cert38ff
import Conjectures.Goldbach.FctNear.Cert38tf
import Conjectures.Goldbach.FctNear.Cert38ft
import Conjectures.Goldbach.FctNear.Sort

/- Adapted from quietsmile, Goldbach FcxBelow, commit 2a01f923031e6377f19dfe204117e544bdccc5ef.
   Sort the exponents. The first one is 2, 3, 4, or at least 5.
   The fourth-power case also admits a square representation. For the first
   three cases each certificate fixes the first exponent p to 2 or 3, the
   second exponent q to 3 through 7 or the pooled class 8 and above, and
   the position of the sum. The third value ranges over a list of powers
   including 1. The three largest lists are split into sections of 2400.

   For each third value the modular matrices select possible second bases.
   A set bit surviving every modulus requires an exact check. FctNearCheck.run_no
   proves that this covers all cases.
   HighProof hashes only sums above the cutoff for three exponents at least 5. -/
namespace FctNearCheck
theorem Cert33ff : run 3 3 false false (pool 4) = true :=
  run_join Cert33ff0 (run_join Cert33ff1 Cert33ff2)
theorem Cert33tf : run 3 3 true false (pool 4) = true :=
  run_join Cert33tf0 (run_join Cert33tf1 Cert33tf2)
theorem Cert33ft : run 3 3 false true (pool 4) = true :=
  run_join Cert33ft0 (run_join Cert33ft1 Cert33ft2)
theorem Cert24ff : run 2 4 false false (pool 4) = true :=
  run_join Cert24ff0 (run_join Cert24ff1 Cert24ff2)
theorem Cert24tf : run 2 4 true false (pool 4) = true :=
  run_join Cert24tf0 (run_join Cert24tf1 Cert24tf2)
theorem Cert24ft : run 2 4 false true (pool 4) = true :=
  run_join Cert24ft0 (run_join Cert24ft1 Cert24ft2)
theorem Cert34ff : run 3 4 false false (pool 4) = true :=
  run_join Cert34ff0 (run_join Cert34ff1 Cert34ff2)
theorem Cert34tf : run 3 4 true false (pool 4) = true :=
  run_join Cert34tf0 (run_join Cert34tf1 Cert34tf2)
theorem Cert34ft : run 3 4 false true (pool 4) = true :=
  run_join Cert34ft0 (run_join Cert34ft1 Cert34ft2)

theorem checked : suite := by
  intro p q hp hp' hq hq'
  interval_cases p <;> interval_cases q
  · exact ⟨Cert23ff, Cert23tf, Cert23ft⟩
  · exact ⟨Cert24ff, Cert24tf, Cert24ft⟩
  · exact ⟨Cert25ff, Cert25tf, Cert25ft⟩
  · exact ⟨Cert26ff, Cert26tf, Cert26ft⟩
  · exact ⟨Cert27ff, Cert27tf, Cert27ft⟩
  · exact ⟨Cert28ff, Cert28tf, Cert28ft⟩
  · exact ⟨Cert33ff, Cert33tf, Cert33ft⟩
  · exact ⟨Cert34ff, Cert34tf, Cert34ft⟩
  · exact ⟨Cert35ff, Cert35tf, Cert35ft⟩
  · exact ⟨Cert36ff, Cert36tf, Cert36ft⟩
  · exact ⟨Cert37ff, Cert37tf, Cert37ft⟩
  · exact ⟨Cert38ff, Cert38tf, Cert38ft⟩

end FctNearCheck

theorem Conjectures.Goldbach.FctNear : (by
  classical
  exact
    ∀ x a y b z c : ℕ, 1 < x → 1 < y → 1 < z → 2 ≤ a → 2 ≤ b → 2 ≤ c →
    a*b+b*c+c*a < a*b*c → Nat.Coprime x y → x^a ≤ y^b → x^a+y^b = z^c → 902576261010649 < z^c →
    z^c ≤ 2^50 → False) := by
  intro x a y b z c hx hy hz ha hb hc ht hco _hxy he hlo hhi
  have bad0 : FctNearCheck.bad (x^a) (y^b) (z^c) :=
    .inr (.inr ⟨he.symm, decide_eq_false (Nat.not_le.mpr hlo)⟩)
  exact FctNearCheck.CaseData.impossible (x := x) (a := a) (y := y) (b := b) (z := z) (c := c)
    ⟨by omega, by omega, by omega, ha, hb, hc, by unfold FctNearCheck.B; omega,
      by unfold FctNearCheck.B; omega, hhi, ht, hco.pow a b, bad0⟩ FctNearCheck.checked
