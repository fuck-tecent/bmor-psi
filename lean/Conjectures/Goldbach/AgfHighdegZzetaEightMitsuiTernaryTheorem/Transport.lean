import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.EightRing

open NumberField
namespace CMGold

theorem transport_odd (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {8} ℚ K]
    (h : ∀ (z : 𝓞 K) (f : 𝓞 K →+* ZMod 2), f z = 1 →
      ∃ p q r : 𝓞 K, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z)
    (z : R8) (hz : parityMap z = 1) :
    ∃ p q r : R8, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z := by
  let e := eightEquiv K
  obtain ⟨p,q,r,hp,hq,hr,he⟩ := h (e z) (parityMap.comp e.symm.toRingHom)
    (by simpa using hz)
  refine ⟨e.symm p,e.symm q,e.symm r,(MulEquiv.prime_iff e.symm).mpr hp,
    (MulEquiv.prime_iff e.symm).mpr hq,(MulEquiv.prime_iff e.symm).mpr hr,?_⟩
  rw [← map_add,← map_add,he,e.symm_apply_apply]

end CMGold
