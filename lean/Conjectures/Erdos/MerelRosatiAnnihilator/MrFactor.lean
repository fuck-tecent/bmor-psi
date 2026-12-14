import Mathlib
import Conjectures.Erdos.MerelRosatiAnnihilator.MrBound

namespace MrBridge

variable {A : Type*} [AddCommGroup A]

def orbit (T : A →+ A) (v : A) (P : Polynomial ℤ) : A :=
  ∑ i ∈ P.support, P.coeff i • (T^[i] v)

theorem orbit_map {C : Type*} [AddCommGroup C] (T : A →+ A) (v : A) (P : Polynomial ℤ)
    (L : A →+ C) (U : C →+ C) (h : ∀ x, L (T x) = U (L x)) :
    L (orbit T v P) = orbit U (L v) P := by
  have ha (i : ℕ) : L (T^[i] v) = U^[i] (L v) := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply', h, ih]
  simp only [orbit, map_sum, map_zsmul, ha]

theorem orbit_shift (T : A →+ A) (v : A) (P : Polynomial ℤ) (n : ℕ) :
    orbit T (n • v - T v) P = n • orbit T v P - T (orbit T v P) := by
  let V : A →+ A := n • AddMonoidHom.id A - T
  have hc (x : A) : V (T x) = T (V x) := by
    change n • T x - T (T x) = T (n • x - T x)
    rw [map_sub, map_nsmul]
  exact (orbit_map T v P V T hc).symm

theorem orbit_pointed (Z T : A →+ A) (v : A)
    (ht : ∀ x, Z (T x) = Z x) (hv : Z v = 0) (P : Polynomial ℤ) :
    Z (orbit T v P) = 0 := by
  have hz (i : ℕ) : Z (T^[i] v) = 0 := by
    induction i with
    | zero => exact hv
    | succ i ih => rwa [Function.iterate_succ_apply', ht]
  simp [orbit, map_sum, hz]

/-- Divisibility by a geometric quotient becomes divisibility inside the
additive group. No assumption of additivity for the descended map is needed. -/
theorem factor (Z T : A →+ A) (v : A) (P : Polynomial ℤ)
    (ht : ∀ x, Z (T x) = Z x) (hv : Z v = 0)
    (n : ℕ) (D : A →+ A)
    (hinj : Function.Injective D) (hzero : ∀ x, Z (D x) = Z x)
    (hcom : ∀ x, D (T x) = T (D x)) (hd : D v = n • v - T v)
    (he : ∃ u, D u = orbit T v P) :
    ∃ u, Z u = 0 ∧ n • u - T u = orbit T v P := by
  obtain ⟨u,hu⟩ := he
  refine ⟨u, ?_, hinj ?_⟩
  · rw [← hzero, hu, orbit_pointed Z T v ht hv]
  rw [map_sub, map_nsmul, hcom, hu, orbit_map T v P D T hcom, hd, orbit_shift]

end MrBridge
