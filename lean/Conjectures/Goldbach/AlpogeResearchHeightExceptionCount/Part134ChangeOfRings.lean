import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part027Expand
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part044HermiteLeakage
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.WittVector.Compare
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part115Hermite
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part122Parameters
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part124GridEnvelope
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part128List
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part131Translation

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.LargeBox
section

/-!
# Central shuttle at a large box

On the unshifted grid, the box is stable by the size and boundary
estimates. Hermite interpolation on the Taylor matrix motion allows
shifting this grid. On the shifted grid, changing one coefficient
gives the central translation. Thus we have all three inputs to the
diagram lemma.

Still before descent here: working over a ring where the shifts live.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open NumberField Filter HorizontalPacket AlgebraicTransport OAI.NumberTheory.ABC.Decoder
open Hermite (nodes copies)
open OAI.NumberTheory.ABC.Transport (Box)

variable {s r d : ℕ} [NeZero s] [NeZero r] [NeZero d] {a L T W : ℝ}
variable {K : Type} [Field K] [NumberField K] {y : 𝓞 K}
variable {R : Type} [CommRing R] [Algebra (𝓞 K) R]

theorem far (interpolate : Hermite.InterpolationBound) (J : JetIndex s r d)
    (p : Parameters r d a L) (C : Code s r y W R)
    (hd : 1000 ≤ d) (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hL : (d : ℝ)^4 ≤ L) (hT : L ≤ T)
    (hW : 1 ≤ W) (range : p.radius * W ≤ T / 2) :
    ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong J.shape a q →
      ∃ D : ℕ, D ≤ q^2 ∧
        Shuttle K P (box R d T)
          (fun x ↦ central d (algebraMap (𝓞 K) R y) * box R d T x)
          (2 * (r * wireCost (nodes p.σ C.D) (copies p.σ q) C.H)) (5 * slack d L) D := by
  let m := nodes p.σ C.D
  have mn : NeZero m := ⟨(p.nodes_pos C.positive).ne'⟩
  let A := Color r m p.M
  let B := Node r m

  filter_upwards [
      interpolate J.shape (by omega) ha ha' p.pos p.small, p.copies_pos,
      eventually_ge_atTop (Fintype.card (Box d T) * Fintype.card A * Fintype.card B)]
    with q interp νpos large
  intro P str
  let ν := copies p.σ q
  have νn : NeZero ν := ⟨νpos.ne'⟩
  refine ⟨Fintype.card (Box d T × A × B × Fin ν), ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      ← mul_assoc, ← mul_assoc, sq]
    exact Nat.mul_le_mul large (p.copies_le q)

  -- The grid arrays.
  let u (k : A × B × Fin ν) := J.motion (paint C.f k.1) (point R k.2.1)
  let v (k : A × B × Fin ν) := J.motion (paint C.f k.1) (C.t + point R k.2.1)
  refine diagram (fun _ ↦ central_comm ..) u v ?_ ?_ ?_
  · intro k
    exact p.absorb J hd hL hT hW range C.s_le C.positive C.square C.deg C.size R k.1 k.2.1
  · intro c
    refine Ride.mono (shift_grid (J.motion (paint C.f c)) C.t ?_) le_rfl p.leak
    intro i base
    have hor := J.horizontal_wire (paint C.f c) base i (NeZero.pos s) C.s_le
      ((degree_paint ..).trans C.deg)
    have along := interp P str K hor (C.t i) C.H C.nonneg (C.shift i)
    simp only [J.eval_wire] at along
    exact along
  · intro j
    exact J.motion_match C.jet j.1 p.wrap

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Coefficients
section

/-!
# Facts for changing coefficients

* Every truncated Witt vector over the prime field has an integer lift.
* Any reductions of the ring of integers to these Witt rings take a
  fixed nonzero algebraic integer to a unit, at all large enough primes.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open OAI.NumberTheory.ABC.Witt Filter NumberField

/-- Over the prime field, Witt vectors have integral representatives. -/
theorem cast_surjective (p s : ℕ) [Fact p.Prime] :
    Function.Surjective (Int.castRingHom (W p s (ZMod p))) := by
  intro y
  let e := (TruncatedWittVector.zmodEquivTrunc p s).trans W.mathRingEquiv.symm
  obtain ⟨z, rfl⟩ := e.surjective y
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨n, (map_intCast e n).symm⟩

variable {K : Type*} [Field K]

/-- Any fixed nonzero algebraic integer reduces to a nonzero element
at all sufficiently large primes. -/
theorem eventually_ne_zero {x : 𝓞 K} (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ φ : 𝓞 K →+* ZMod p, φ x ≠ 0 := by
  obtain ⟨n, hn, hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) x).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hx)
  filter_upwards [eventually_gt_atTop n.natAbs] with p hp φ h0
  have hz : (n : ZMod p) = 0 := by simpa [h0] using map_dvd φ hd
  have hdiv : (p : ℤ) ∣ n := (CharP.intCast_eq_zero_iff _ p n).mp hz
  exact hp.not_ge <| Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv)

/-- Witt images of a nonzero algebraic integer are eventually units. -/
theorem eventually_witt_isUnit {x : 𝓞 K} (hx : x ≠ 0) (s : ℕ) [NeZero s] :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p s (ZMod p)), IsUnit (φ x) := by
  filter_upwards [eventually_ne_zero hx] with p hp _ φ
  exact (W.isUnit_iff _).mpr (isUnit_iff_ne_zero.mpr <| hp (W.base.comp φ))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.ChangeOfRings
section

/-!
# Changing rings in transport

* Extend WJ transports from integer masks over packets pulled back along
  reduction. In fact, over a prime field, every Witt mask has an integer
  representative, so simultaneous translations by any Witt mask are
  covered.
* Descend transports using masks over a localization between lists of
  algebraic integer masks. Restricting to sufficiently large primes, we
  can indeed reduce the intermediate masks.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open NumberField Filter HorizontalPacket OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra

variable {d s : ℕ} [NeZero s] {ι κ : Type} [Fintype ι] [Fintype κ]
variable {P : Families d s} {h ℓ : ℝ} {D : ℕ}

section Integer

variable (K R : Type) [Field K] [CharZero K] [CommRing R] [Algebra (𝓞 K) R]
  {x y : ι → G d ℤ}

theorem Good.of_int {M : Matrix ι ι ℤ} (t : OAI.NumberTheory.ABC.Transport.Good P.onInt x y M h ℓ) :
    Good K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y)
      (M.map (Int.castRingHom _)) h ℓ := by
  constructor
  · intro _
    change ((Int.castRingHom (𝓞 K)).mapMatrix _).det ≠ 0
    rw [← RingHom.map_det, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr t.det_ne
  · intro v i
    simpa [InfinitePlace.map_intCast, Int.norm_eq_abs] using t.row i
  filter_upwards [t.leaks] with p hp _ φ g
  have he : (M.map (Int.castRingHom _)).map (residue K φ) = OAI.NumberTheory.ABC.Transport.red p M := by
    ext i j
    simp [OAI.NumberTheory.ABC.Transport.red]
  obtain ⟨z, rfl⟩ := Unitriangular.map_surjective (cast_surjective p s) g
  have hc : φ.comp (Int.castRingHom R) = Int.castRingHom _ := Subsingleton.elim _ _
  rw [he]
  simp only [Function.comp_apply, ← Unitriangular.map_comp, hc, ← map_mul]
  exact hp z

theorem Trip.of_int (t : OAI.NumberTheory.ABC.Transport.Trip P.onInt x y h ℓ) :
    Trip K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, Good.of_int K R t⟩

theorem Ride.of_int (t : OAI.NumberTheory.ABC.Transport.Ride P.onInt x y h ℓ) :
    Ride K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ :=
  ⟨Trip.of_int K R t.forward, Trip.of_int K R t.backward⟩

/-- Integer transports over packets pulled back from Witt masks
give algebraic transports at the same costs. -/
theorem Shuttle.of_int {y : κ → G d ℤ} (t : OAI.NumberTheory.ABC.Transport.Shuttle P.onInt x y h ℓ D) :
    Shuttle K P (Unitriangular.map (Int.castRingHom R) ∘ x)
      (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => Ride.of_int K R (t.ride hd hf hg)⟩

end Integer

section Localization

variable {K R : Type} [Field K] [CommRing R] [Algebra (𝓞 K) R]
  {x y : ι → G d (𝓞 K)}
  (u : 𝓞 K) (hu : u ≠ 0) [IsLocalization.Away u R]

include hu

theorem Good.delocalize {M : Matrix ι ι (𝓞 K)}
    (t : Good K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) M h ℓ) :
    Good K P x y M h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks, eventually_witt_isUnit hu s] with p hp hp' _ φ g
  obtain ⟨ψ, rfl⟩ : ∃ ψ : R →+* W p s (ZMod p), ψ.comp (algebraMap (𝓞 K) R) = φ :=
    ⟨_, IsLocalization.Away.lift_comp u (hp' φ)⟩
  exact hp ψ g

theorem Trip.delocalize
    (t : Trip K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ) :
    Trip K P x y h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, Good.delocalize u hu t⟩

theorem Ride.delocalize
    (t : Ride K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ) :
    Ride K P x y h ℓ :=
  ⟨Trip.delocalize u hu t.forward, Trip.delocalize u hu t.backward⟩

/-- Transports over a localization suffice. -/
theorem Shuttle.delocalize {y : κ → G d (𝓞 K)}
    (t : Shuttle K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ D) :
    Shuttle K P x y h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => Ride.delocalize u hu (t.ride hd hf hg)⟩

end Localization

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

end
end
