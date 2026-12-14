import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.EnvelopeCore
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Long
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert12
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert20
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert24
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert28
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert36
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert40
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert44
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert48
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert52
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert56
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert60
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert68
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert72
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert76
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert80
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert84
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert88
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert92
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert96
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert100
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cert104

namespace QuadAP

theorem covered_nonpower {q a : ℕ} (hm : Even4AP.Good q)
    (ha : a < q) (hc : a.Coprime q) : LaneBridge.Covered q a := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Cert12.covered ha hc
  · exact Cert20.covered ha hc
  · exact Cert24.covered ha hc
  · exact Cert28.covered ha hc
  · exact Cert36.covered ha hc
  · exact Cert40.covered ha hc
  · exact Cert44.covered ha hc
  · exact Cert48.covered ha hc
  · exact Cert52.covered ha hc
  · exact Cert56.covered ha hc
  · exact Cert60.covered ha hc
  · exact Cert68.covered ha hc
  · exact Cert72.covered ha hc
  · exact Cert76.covered ha hc
  · exact Cert80.covered ha hc
  · exact Cert84.covered ha hc
  · exact Cert88.covered ha hc
  · exact Cert92.covered ha hc
  · exact Cert96.covered ha hc
  · exact Cert100.covered ha hc
  · exact Cert104.covered ha hc

theorem nonpower {q a n : ℕ} (hm : Even4AP.Good q) (ha : a < q) (hc : a.Coprime q)
    (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |(∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) -
      (n : ℝ) / q.totient| ≤ 4 * Real.sqrt (n : ℝ) := by
  have h := covered_nonpower hm ha hc
  exact of_covers_of_long long_bound hm ha hc hl hu (fun _ hi => h.cell hi)

end QuadAP
