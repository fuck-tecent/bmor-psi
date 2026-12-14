import Conjectures.Legendre.RedAExactDivisorModel.CertHighCost
import Conjectures.Legendre.RedAExactDivisorModel.CertHighData
import Conjectures.Legendre.RedAExactDivisorModel.CertInitialPack

section PartCertHighBlock

namespace LegendreFloor.RedA.Cert

def highBlock (h y count : ℕ) : Bool :=
  (List.range count).all fun k => highCheck fastReserve (fastCost packedHigh) h (y+k)

theorem highBlock_at {h y count : ℕ} (hc : highBlock h y count = true)
    {k : ℕ} (hl : y ≤ k) (hu : k < y+count) :
    highCheck fastReserve (fastCost packedHigh) h k = true := by
  have ht := List.all_eq_true.mp hc (k-y) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using ht

end LegendreFloor.RedA.Cert

end PartCertHighBlock

section PartCertHighKernel0

namespace LegendreFloor.RedA.Cert

set_option maxRecDepth 600000 in
set_option maxHeartbeats 1000000000 in
theorem highBlock0_verified : highBlock 0 0 1 = true := by decide +kernel

end LegendreFloor.RedA.Cert

end PartCertHighKernel0

section PartCertHighKernel1

namespace LegendreFloor.RedA.Cert

set_option maxRecDepth 600000 in
set_option maxHeartbeats 1000000000 in
theorem highBlock1_verified : highBlock 1 126 14 = true := by decide +kernel

end LegendreFloor.RedA.Cert

end PartCertHighKernel1

section PartCertHighKernel2

namespace LegendreFloor.RedA.Cert

set_option maxRecDepth 600000 in
set_option maxHeartbeats 1000000000 in
theorem highBlock2_verified : highBlock 1 140 18 = true := by decide +kernel

end LegendreFloor.RedA.Cert

end PartCertHighKernel2

section PartCertHighKernel3

namespace LegendreFloor.RedA.Cert

set_option maxRecDepth 600000 in
set_option maxHeartbeats 1000000000 in
theorem highBlock3_verified : highBlock 1 158 37 = true := by decide +kernel

end LegendreFloor.RedA.Cert

end PartCertHighKernel3

section PartCertHighKernel4

namespace LegendreFloor.RedA.Cert

set_option maxRecDepth 600000 in
set_option maxHeartbeats 1000000000 in
theorem highBlock4_verified : highBlock 1 195 85 = true := by decide +kernel

end LegendreFloor.RedA.Cert

end PartCertHighKernel4

section PartCertHighKernel5

namespace LegendreFloor.RedA.Cert

set_option maxRecDepth 600000 in
set_option maxHeartbeats 1000000000 in
theorem highBlock5_verified : highBlock 2 252 28 = true := by decide +kernel

end LegendreFloor.RedA.Cert

end PartCertHighKernel5

section PartCertHighFinal

namespace LegendreFloor.RedA.Cert

theorem high_verified (h y : ℕ) (ha : 126*h ≤ y) (hb : y ≤ 279*h) (hc : y < 280) :
    highCheck fastReserve (fastCost packedHigh) h y = true := by
  have hh : h ≤ 2 := by omega
  interval_cases h
  · exact highBlock_at highBlock0_verified (by omega) (by omega)
  · by_cases h₁ : y < 140
    · exact highBlock_at highBlock1_verified (by omega) (by omega)
    by_cases h₂ : y < 158
    · exact highBlock_at highBlock2_verified (by omega) (by omega)
    by_cases h₃ : y < 195
    · exact highBlock_at highBlock3_verified (by omega) (by omega)
    exact highBlock_at highBlock4_verified (by omega) (by omega)
  · exact highBlock_at highBlock5_verified (by omega) (by omega)

private theorem highLP {p : ProjectionData} {table : HighTable}
    (hK : p.K = 280) (hA : p.A = 126) (hb : p.b = 1) (hN : p.N = 9)
    (hP : p.P = 2923 / 1000) (hW : p.W = highW)
    (hR : ∀ n t, p.L n t = (curveReserve n t : ℝ) / RedGrid.T)
    (hu : ∀ i s h y, p.visible i s h y → p.pilot i s = u i s)
    (hc : HighCovered p table)
    (ht : ∀ h y, 126*h ≤ y → y ≤ 279*h → y < 280 →
      highCheck fastReserve (fastCost table) h y = true) : ProjectionLP p := by
  have hr (n t : ℕ) : p.L n t = (fastReserve n t : ℝ) / RedGrid.T := by
    rw [fastReserve_eq, hR]
  exact @projectionLP_of_highCheck p fastReserve (fastCost table) hK hA hb hN hP hr hu
    (row_le_fastCost hK hA hN hW hc) ht

theorem projectionLP_of_cover (h : HighCovered instanceData packedHigh) :
    ProjectionLP instanceData := by
  have hu (i s h y : ℕ) (hv : instanceData.visible i s h y) :
      instanceData.pilot i s = u i s := by
    have hi : i ≤ 9 := hv.1
    have ht : s+y < 280 := hv.2.2.2.2.2
    change (if i ≤ 9 ∧ s ≤ 297 then u i s else 0) = u i s
    rw [ite_eq_left ⟨hi,by omega⟩]
  exact @highLP instanceData packedHigh rfl rfl rfl rfl rfl rfl instance_reserve hu h high_verified

end LegendreFloor.RedA.Cert

end PartCertHighFinal
