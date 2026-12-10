import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic.Ring

namespace ParshinThickness

/-- An association witnessed in the stalk at p is witnessed throughout some
principal affine neighbourhood of p.  The ring may have zero divisors. -/
theorem spread_unit_multiple {B : Type*} [CommRing B] (p : Ideal B) [p.IsPrime]
    (h a : B) (hp : ∃ u : (Localization.AtPrime p)ˣ,
      algebraMap B (Localization.AtPrime p) h = u * algebraMap B _ a) :
    ∃ t ∉ p, ∃ u : (Localization.Away t)ˣ,
      algebraMap B (Localization.Away t) h = u * algebraMap B _ a := by
  classical
  let L := Localization.AtPrime p
  let f := algebraMap B L
  obtain ⟨u,hu⟩ := hp
  obtain ⟨⟨c,d⟩,hcd⟩ := IsLocalization.surj p.primeCompl (u : L)
  have hcu : IsUnit (f c) := hcd ▸ u.isUnit.mul (IsLocalization.map_units L d)
  have hc : c ∈ p.primeCompl := (IsLocalization.AtPrime.isUnit_to_map_iff L p c).mp hcu
  have hm : f (d * h) = f (c * a) := by
    change algebraMap B L _ = algebraMap B L _
    rw [map_mul, map_mul, hu, ← hcd]
    ring
  obtain ⟨e,he⟩ := (IsLocalization.eq_iff_exists p.primeCompl L).mp hm
  let t : B := (e : B) * ((d : B) * c)
  have ht : t ∈ p.primeCompl := p.primeCompl.mul_mem e.2 (p.primeCompl.mul_mem d.2 hc)
  let A := Localization.Away t
  let g := algebraMap B A
  have hut : IsUnit (g t) := IsLocalization.Away.algebraMap_isUnit t
  have huu : IsUnit (g (e : B)) ∧ IsUnit (g (d : B)) ∧ IsUnit (g c) := by
    simpa only [t, map_mul, IsUnit.mul_iff] using hut
  obtain ⟨ue, hue⟩ := huu.1
  obtain ⟨ud, hud⟩ := huu.2.1
  obtain ⟨uc, huc⟩ := huu.2.2
  refine ⟨t, ht, uc * ud⁻¹, ?_⟩
  change g h = _ * g a
  have heq : (ue : A) * ((ud : A) * g h) = ue * ((uc : A) * g a) := by
    simpa only [hue, hud, huc, map_mul] using congrArg g he
  have eq := ue.isUnit.mul_right_inj.mp heq
  calc
    g h = (↑ud⁻¹ : A) * ((ud : A) * g h) := by simp
    _ = (↑ud⁻¹ : A) * ((uc : A) * g a) := by rw [eq]
    _ = ↑(uc * ud⁻¹) * g a := by rw [Units.val_mul]; ring

theorem spread_thickness_exponent {B : Type*} [CommRing B] (p : Ideal B) [p.IsPrime]
    [IsDomain (Localization.AtPrime p)] [IsDiscreteValuationRing (Localization.AtPrime p)]
    (h π : B) (hn : algebraMap B (Localization.AtPrime p) h ≠ 0)
    (hπ : Irreducible (algebraMap B (Localization.AtPrime p) π)) :
    ∃ (m : ℕ) (t : B), t ∉ p ∧ ∃ u : (Localization.Away t)ˣ,
      algebraMap B (Localization.Away t) h = u * (algebraMap B _ π) ^ m := by
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn hπ
  obtain ⟨t, ht, v, hv⟩ := spread_unit_multiple p h (π ^ m)
    ⟨u, by simpa only [map_pow] using hu⟩
  exact ⟨m, t, ht, v, by simpa only [map_pow] using hv⟩

end ParshinThickness
