import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseAna4
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod01
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod02
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod03
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod05
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod06
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod07
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod08
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod09
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod10
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod11
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod12
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod13
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod14
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod15

/-
Based on the proof bundle by Minervaowl7,
https://github.com/Minervaowl7/goldbach-cut-4791bc7b-6e0f1bf5 (MIT License).
Also includes the rank wheel, root compaction and mod 55 orbit block changes of PR 1
by fchvvjchvccj-cmyk on that repository. Changes by grass2333: the large cached
declarations are split per row and per coordinate to lower peak memory.

Copyright (c) 2026 Minervaowl7

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
namespace Task4791Entry

theorem psiAP_nat_eq_mesh_psi (q a n : ℕ) :
    Conjectures.Goldbach.GmUnsmoothPsiApAux.psiAP (n : ℝ) q a = Low43.Mesh.psi q a n := by
  unfold Conjectures.Goldbach.GmUnsmoothPsiApAux.psiAP Low43.Mesh.psi
  rw [Nat.floor_natCast]
  have hsub : (Finset.Icc 1 n).filter (fun k => Nat.ModEq q k a) ⊆
      (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q) := by
    intro k hk
    obtain ⟨hI, hmod⟩ := Finset.mem_filter.mp hk
    obtain ⟨_, hkn⟩ := Finset.mem_Icc.mp hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmod⟩
  refine Finset.sum_subset hsub ?_
  intro k hk hnot
  obtain ⟨hr, hmod⟩ := Finset.mem_filter.mp hk
  have hkn : k ≤ n := by have := Finset.mem_range.mp hr; omega
  have hk0 : k = 0 := by
    by_contra hnz
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkn⟩, hmod⟩)
  subst hk0
  simp

theorem lowBand_of_psi {q : ℕ} (hq : q ∈ Task4791Analytic.oddComps105)
    (h : Task4791Bridge.LowBandPsiOK q) :
    ∀ a < q, a.Coprime q → ∀ x : ℕ, 10 ^ 12 ≤ x → x ≤ Task4791Analytic.highCut q →
      |Task4791Analytic.thetaAP x q a - (x : ℝ) / (q.totient : ℝ)| ≤
        Task4791Analytic.rhsTheta (x : ℝ) := fun a ha hcop x hxLo hxHi => by
  obtain ⟨hlo, hhi⟩ := h a ha hcop x hxLo hxHi
  exact Task4791Analytic.theta_of_psi_low hq ha hcop hxLo
    (by rw [psiAP_nat_eq_mesh_psi]; exact hlo)
    (by rw [psiAP_nat_eq_mesh_psi]; exact hhi)

end Task4791Entry

theorem Conjectures.Cuts.Task4791bc7b846a11d507c88136 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1 ∧ Nat.Prime x11, Real.log ↑x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - (Real.log (4 : ℝ) * √↑x3 + (2 : ℝ) * ↑x3 ^ (1 / 3 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 hle105 hodd hnp hlt hcop hx12
  have hmem : x1 ∈ Task4791Analytic.oddComps105 :=
    Task4791Analytic.mem_oddComps105 h3 hle105 hodd hnp
  change |Task4791Analytic.thetaAP x3 x1 x2 - (x3 : ℝ) / (x1.totient : ℝ)| ≤
    Task4791Analytic.rhsTheta (x3 : ℝ)
  by_cases hx : Task4791Analytic.highCut x1 ≤ x3
  · exact Task4791Analytic.theta_high_band hmem hlt hcop hx
  · have hle : x3 ≤ Task4791Analytic.highCut x1 := by omega
    have hmem' := hmem
    simp only [Task4791Analytic.oddComps105, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_9 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_15 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_21 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_25 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_27 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_33 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_35 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_39 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_45 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_49 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_51 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_55 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_57 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_63 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_65 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_69 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_75 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_77 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_81 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_85 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_87 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_91 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_93 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_95 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_99 x2 hlt hcop x3 hx12 hle
    · exact Task4791Entry.lowBand_of_psi hmem' Task4791Bundle.low_105 x2 hlt hcop x3 hx12 hle
