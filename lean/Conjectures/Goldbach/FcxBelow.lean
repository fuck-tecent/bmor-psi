import Mathlib
import Conjectures.Goldbach.FcxBelow.Cert23ff
import Conjectures.Goldbach.FcxBelow.Cert23tf
import Conjectures.Goldbach.FcxBelow.Cert23ft
import Conjectures.Goldbach.FcxBelow.Cert33ff0
import Conjectures.Goldbach.FcxBelow.Cert33ff1
import Conjectures.Goldbach.FcxBelow.Cert33ff2
import Conjectures.Goldbach.FcxBelow.Cert33tf0
import Conjectures.Goldbach.FcxBelow.Cert33tf1
import Conjectures.Goldbach.FcxBelow.Cert33tf2
import Conjectures.Goldbach.FcxBelow.Cert33ft0
import Conjectures.Goldbach.FcxBelow.Cert33ft1
import Conjectures.Goldbach.FcxBelow.Cert33ft2
import Conjectures.Goldbach.FcxBelow.Cert24ff0
import Conjectures.Goldbach.FcxBelow.Cert24ff1
import Conjectures.Goldbach.FcxBelow.Cert24ff2
import Conjectures.Goldbach.FcxBelow.Cert24tf0
import Conjectures.Goldbach.FcxBelow.Cert24tf1
import Conjectures.Goldbach.FcxBelow.Cert24tf2
import Conjectures.Goldbach.FcxBelow.Cert24ft0
import Conjectures.Goldbach.FcxBelow.Cert24ft1
import Conjectures.Goldbach.FcxBelow.Cert24ft2
import Conjectures.Goldbach.FcxBelow.Cert34ff0
import Conjectures.Goldbach.FcxBelow.Cert34ff1
import Conjectures.Goldbach.FcxBelow.Cert34ff2
import Conjectures.Goldbach.FcxBelow.Cert34tf0
import Conjectures.Goldbach.FcxBelow.Cert34tf1
import Conjectures.Goldbach.FcxBelow.Cert34tf2
import Conjectures.Goldbach.FcxBelow.Cert34ft0
import Conjectures.Goldbach.FcxBelow.Cert34ft1
import Conjectures.Goldbach.FcxBelow.Cert34ft2
import Conjectures.Goldbach.FcxBelow.Cert25ff
import Conjectures.Goldbach.FcxBelow.Cert25tf
import Conjectures.Goldbach.FcxBelow.Cert25ft
import Conjectures.Goldbach.FcxBelow.Cert35ff
import Conjectures.Goldbach.FcxBelow.Cert35tf
import Conjectures.Goldbach.FcxBelow.Cert35ft
import Conjectures.Goldbach.FcxBelow.Cert26ff
import Conjectures.Goldbach.FcxBelow.Cert26tf
import Conjectures.Goldbach.FcxBelow.Cert26ft
import Conjectures.Goldbach.FcxBelow.Cert36ff
import Conjectures.Goldbach.FcxBelow.Cert36tf
import Conjectures.Goldbach.FcxBelow.Cert36ft
import Conjectures.Goldbach.FcxBelow.Cert27ff
import Conjectures.Goldbach.FcxBelow.Cert27tf
import Conjectures.Goldbach.FcxBelow.Cert27ft
import Conjectures.Goldbach.FcxBelow.Cert37ff
import Conjectures.Goldbach.FcxBelow.Cert37tf
import Conjectures.Goldbach.FcxBelow.Cert37ft
import Conjectures.Goldbach.FcxBelow.Cert28ff
import Conjectures.Goldbach.FcxBelow.Cert28tf
import Conjectures.Goldbach.FcxBelow.Cert28ft
import Conjectures.Goldbach.FcxBelow.Cert38ff
import Conjectures.Goldbach.FcxBelow.Cert38tf
import Conjectures.Goldbach.FcxBelow.Cert38ft
import Conjectures.Goldbach.FcxBelow.Sort

/- Sort the exponents. The first one is 2, 3, 4, or at least 5.
   The fourth-power case also admits a square representation. For the first
   three cases each certificate fixes the first exponent p to 2 or 3, the
   second exponent q to 3 through 7 or the pooled class 8 and above, and
   the position of the sum. The third value ranges over a list of powers
   including 1. The three largest lists are split into sections of 2400.

   For each third value the modular matrices select possible second bases.
   A set bit surviving every modulus requires an exact check. Fcx.run_no
   proves that this covers all cases.
   HighProof handles three exponents at least 5 by folding residue masks. -/
namespace Fcx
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

end Fcx

theorem Conjectures.Goldbach.FcxBelow : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    let table : Finset (ℕ × ℕ × ℕ) := {(1, 8, 9), (32, 49, 81), (169, 343, 512), (128, 4913, 5041), (243, 14641, 14884), (410338673, 443688652450511, 443689062789184), (2827145944, 4899400744681, 4902227890625), (794537372728, 234466010672089, 235260548044817), (11688200277601, 890888060733048, 902576261010649), (1406408618241, 2399506333156, 3805914951397)}
    ∀ x a y b z c : ℕ, sol x a y b z c → z^c ≤ 902576261010649 → (x^a,y^b,z^c) ∈ table) := by
  dsimp only
  intro x a y b z c h hb
  obtain ⟨hx,hy,hz,ha,hb',hc,ht,hco,hxy,he⟩ := h
  exact Fcx.finish Fcx.checked hx hy hz ha hb' hc ht hco hxy he hb
