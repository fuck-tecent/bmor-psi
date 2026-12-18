import Conjectures.Goldbach.AlpogeResearchOcticBoundary.ORPlane

namespace Goldbach.Boundary

open scoped Classical
noncomputable section

variable {R : Type*} [CommRing R]

/-- If the two pairs are both opposite modulo 32, the quartic is
exactly halfway between multiples of 2^19. -/
theorem high_bit_residue (s p t : ℤ) (hs : 32 ∣ s) (hp : 32 ∣ p+1) (ht : 32 ∣ t+1) :
    quartic (s^2-4*(p+t)) p t % (2^19) = 2^18 := by
  obtain ⟨a,rfl⟩ := hs
  obtain ⟨b,hb⟩ := hp
  obtain ⟨c,hc⟩ := ht
  rw [show p=32*b-1 by omega,show t=32*c-1 by omega]
  unfold quartic
  ring_nf
  omega

theorem high_bit {s p t : ℤ} (hs : 32 ∣ s) (hp : 32 ∣ p+1) (ht : 32 ∣ t+1) :
    quartic (s^2-4*(p+t)) p t ≠ 0 := by
  have h := high_bit_residue s p t hs hp ht
  intro e
  rw [e, Int.zero_emod] at h
  norm_num at h

theorem halve_test {s p t : ℤ} (h : 8 ∣ s^2-4*(p+t)) :
    2 ∣ s ∧ ((s % 4 = 2 ∧ (p+t) % 2 = 1) ∨ (4 ∣ s ∧ 2 ∣ p+t)) := by
  by_cases hs : 2 ∣ s
  · obtain ⟨a,rfl⟩ := hs
    by_cases ha : 2 ∣ a
    · obtain ⟨b,rfl⟩ := ha
      ring_nf at h
      omega
    obtain ⟨b,hb⟩ : ∃ b : ℤ, a=2*b+1 := ⟨a/2,by omega⟩
    subst a
    ring_nf at h
    omega
  obtain ⟨b,hb⟩ : ∃ b : ℤ, s=2*b+1 := ⟨s/2,by omega⟩
  subst s
  ring_nf at h
  omega

end
end Goldbach.Boundary
