import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density

/-! Prime strips with strict endpoints, using the bands of
`PortWangSieveS1BaseCountLowerPremise.Density`. -/
noncomputable section
namespace Wang2.Reverse

open Finset WangSieve Dyadic2k.RI Filter

def strip (N K j : ℕ) (v : ℝ) : Finset ℕ :=
  (band (v * K / j) (v * K / (j - 1 : ℕ)) N).filter
    (fun p => (p:ℝ) < (N:ℝ) ^ (v * K / (j - 1 : ℕ)))

theorem mem_strip {N K j p : ℕ} {v : ℝ} :
    p ∈ strip N K j v ↔ p.Prime ∧ Odd p ∧ ¬ p ∣ N ∧
      (N:ℝ) ^ (v * K / j) < (p:ℝ) ∧ (p:ℝ) < (N:ℝ) ^ (v * K / (j - 1 : ℕ)) := by
  rw [strip, mem_filter, band_mem]
  exact ⟨fun ⟨⟨hp,ho,hn,hl,_⟩,hu⟩ => ⟨hp,ho,hn,hl,hu⟩,
    fun ⟨hp,ho,hn,hl,hu⟩ => ⟨⟨hp,ho,hn,hl,hu.le⟩,hu⟩⟩

end Wang2.Reverse
