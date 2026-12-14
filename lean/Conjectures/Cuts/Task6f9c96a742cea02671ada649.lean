import Mathlib
import Main
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests3P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests5P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests7P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests11P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests13P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests17P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests19P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests23P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests29P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests31P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests37P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests41P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests43P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests47P1

/- Apache License 2.0. Public wheel identities by @wanyank and endpoint summation by @albertlong007.
   Codex, 2026-12-12. The present proof combines a variable stride mesh,
   prime cyclic tables, signed integer intervals and exact coverage of the given range. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem Conjectures.Cuts.Task6f9c96a742cea02671ada649 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → (10 : ℕ) ^ (11 : ℕ) < x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3) := by
  intro q a x low high parity prime ha hc _ fromX toX
  have choices : ∀ t : Fin 53, 3 ≤ t.val → t.val % 2 = 1 → t.val.Prime →
      t.val=3 ∨ t.val=5 ∨ t.val=7 ∨ t.val=11 ∨ t.val=13 ∨ t.val=17 ∨ t.val=19 ∨ t.val=23 ∨ t.val=29 ∨ t.val=31 ∨ t.val=37 ∨ t.val=41 ∨ t.val=43 ∨ t.val=47 := by decide +kernel
  have h := choices ⟨q,by omega⟩ low (Nat.odd_iff.mp parity) prime
  change q=3 ∨ q=5 ∨ q=7 ∨ q=11 ∨ q=13 ∨ q=17 ∨ q=19 ∨ q=23 ∨ q=29 ∨ q=31 ∨ q=37 ∨ q=41 ∨ q=43 ∨ q=47 at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Astra.P3.bound a ha hc x fromX toX
  · exact Astra.P5.bound a ha hc x fromX toX
  · exact Astra.P7.bound a ha hc x fromX toX
  · exact Astra.P11.bound a ha hc x fromX toX
  · exact Astra.P13.bound a ha hc x fromX toX
  · exact Astra.P17.bound a ha hc x fromX toX
  · exact Astra.P19.bound a ha hc x fromX toX
  · exact Astra.P23.bound a ha hc x fromX toX
  · exact Astra.P29.bound a ha hc x fromX toX
  · exact Astra.P31.bound a ha hc x fromX toX
  · exact Astra.P37.bound a ha hc x fromX toX
  · exact Astra.P41.bound a ha hc x fromX toX
  · exact Astra.P43.bound a ha hc x fromX toX
  · exact Astra.P47.bound a ha hc x fromX toX
