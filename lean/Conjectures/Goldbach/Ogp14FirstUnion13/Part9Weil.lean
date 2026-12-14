import Conjectures.Goldbach.Ogp14FirstUnion13.Part7Shifts

open OAI.NumberTheory.Transcendence Arith
open Artin Artin.Actions ArtinLines IdealCount FiniteLevel Filter
open scoped Classical
noncomputable section
namespace SixFields

namespace LocalDifferent
open WeierstrassCurve TauCeti.Isogeny Local
variable {W : WeierstrassCurve ℤ} {P : Fin 6 → (Curve W).Point}
  {l p : Nat.Primes} [Fact l.val.Prime] (d : Division P l)

def tl : V l.val →ₗ[ZMod l.val] AddSubgroup.torsionBy (Geo W) (l.val : ℤ) :=
  (d.t.codRestrict _ fun x => AddSubgroup.torsionBy.nsmul_iff.mpr
    ((d.torsion _).mp ⟨x,rfl⟩)).toZModLinearMap l.val

omit [Fact l.val.Prime] in
lemma roots_fixed (ι : EmbP p) (hne : p.val ≠ l.val) (s : GQp p.val)
    (hs : s ∈ inertia p.val) (z : rootsOfUnity l.val qbar) :
    restrictRootsOfUnity (resQ ι s).toRingEquiv.toRingHom l.val z = z := by
  apply Subtype.ext
  apply Units.ext
  rw [restrictRootsOfUnity_coe_apply]
  apply ι.injective
  change ι (resQ ι s _) = _
  rw [resQ_apply]
  apply (mem_unram p.val).mp _ s hs
  apply root_mem_unram (n := l.val) (fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq p.property l.property).mp h))
  rw [← map_pow, show (z.val.val ^ l.val) = 1 by
    simpa using congrArg Units.val z.property, map_one]

lemma transport_tl (σ : GQ) (x : V l.val) :
    let f := σ.toRingEquiv.toRingHom
    let E := W.baseChange qbar
    AddEquiv.torsionByCongr
      (AddEquiv.cast (M := fun V : WeierstrassCurve qbar ↦ V.toAffine.Point)
        (DivisionAux.base_twice (W := W) f)) l.val
        (E.torsionMapAlong f l.val (tl d x)) = tl d (d.g σ x) := by
  intro f E
  apply Subtype.ext
  change AddEquiv.cast (M := fun V : WeierstrassCurve qbar ↦ V.toAffine.Point)
    (DivisionAux.base_twice (W := W) f)
       ((E.torsionMapAlong f l.val (tl d x)).val) = d.t (d.g σ x)
  rw [coe_torsionMapAlong_apply, AddEquiv.cast_apply, ← d.onTorsion]
  change cast _ (Affine.Point.mapAlong f f.injective (W := E) (d.t x)) = _
  cases d.t x with
  | zero => exact Affine.Point.cast_zero (DivisionAux.base_twice (W := W) f)
  | some a b h => rw [Affine.Point.mapAlong_some, Affine.Point.cast_some (DivisionAux.base_twice (W := W) f)]; rfl

variable [(Rational W).IsElliptic]
set_option maxHeartbeats 1200000 in
lemma inertia_fixed_unipotent (ι : EmbP p) (hne : p.val ≠ l.val)
    (s : GQp p.val) (hs : s ∈ inertia p.val)
    {x : V l.val} (hx : x ≠ 0) (h : d.g (resQ ι s) x = x) :
    ∀ y, d.g (resQ ι s) (d.g (resQ ι s) y - y) = d.g (resQ ι s) y - y := by
  let E := W.baseChange qbar
  have : E.IsElliptic := DivisionAux.elliptic
  have hl : (l.val : qbar) ≠ 0 := Nat.cast_ne_zero.mpr l.property.ne_zero
  let B := weilPairingBilin E l.val hl
  let φ := (B (tl d x)).comp (tl d)
  have hu : φ ≠ 0 := by
    intro hz
    have he : tl d x = 0 := by
      apply separatingLeft_weilPairingBilin E l.val hl
      intro z
      obtain ⟨i,hi⟩ := (d.torsion z.val).mpr
        (AddSubgroup.torsionBy.nsmul_iff.mp z.property)
      rw [show z = tl d i from Subtype.ext hi.symm]
      exact LinearMap.congr_fun hz i
    exact hx (d.inj ((congrArg Subtype.val he).trans (map_zero d.t).symm))
  have hk : Submodule.span (ZMod l.val) {x} = φ.ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact (isAlt_weilPairingBilin E l.val hl) (tl d x)
    rw [finrank_span_singleton hx]
    have hn := φ.finrank_range_add_finrank_ker
    rw [show Module.finrank (ZMod l.val) (V l.val) = 2 by simp [V]] at hn
    have hp : 0 < Module.finrank (ZMod l.val) φ.range := Module.finrank_pos_iff.mpr
      (Submodule.nontrivial_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp hu))
    omega
  intro y
  have hm : d.g (resQ ι s) y - y ∈ φ.ker := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    let f := (resQ ι s).toRingEquiv.toRingHom
    have he := weilPairing_torsionByCongr_cast
      (DivisionAux.base_twice (W := W) f) l.val hl
      (E.torsionMapAlong f l.val (tl d x)) (E.torsionMapAlong f l.val (tl d y))
    rw [transport_tl d (resQ ι s) x, transport_tl d (resQ ι s) y, h,
        weilPairing_torsionMapAlong, roots_fixed ι hne s hs] at he
    exact he
  rw [← hk] at hm
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  rw [← hc, ZMod.map_smul, h]
end LocalDifferent

variable {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]
    (P : Fin 6 → (Curve W).Point) (D : Family P)

namespace LocalDifferent
open Local
variable {l : Nat.Primes}

def PotentiallyUnipotent (A : ℕ) (p : Nat.Primes) (ι : EmbP p) (U : Layer 6 l) : Prop :=
  ∃ H : Subgroup (GQp p.val), 0 < H.relIndex (inertia p.val) ∧ H.relIndex (inertia p.val) ≤ A ∧
    ∀ s ∈ H, s ∈ inertia p.val → ∀ x, U.g (resQ ι s) (U.g (resQ ι s) x - x) =
      U.g (resQ ι s) x - x

/-- One torsion point over an extension of bounded ramification index
suffices at a bad place. The point may depend on the embedding and the level. -/
def FixedPointAt (W : WeierstrassCurve ℤ) (p : Nat.Primes) : Prop :=
  ∃ A : ℕ, ∀ l : Nat.Primes, A ≤ l.val → p.val ≠ l.val → ∀ ι : EmbP p,
    ∃ H : Subgroup (GQp p.val), 0 < H.relIndex (inertia p.val) ∧
      H.relIndex (inertia p.val) ≤ A ∧ ∃ T : Geo W, l.val • T = 0 ∧ T ≠ 0 ∧
        ∀ s ∈ H, s ∈ inertia p.val → act W (resQ ι s) T = T

lemma uniform_of_fixed (hbad : ∀ p : Nat.Primes, p.val ∣ W.Δ.natAbs → FixedPointAt W p) :
    ∃ A N : ℕ, ∀ l : Nat.Primes, N ≤ l.val → ∀ p : Nat.Primes,
      p.val ≠ l.val → p.val ∣ W.Δ.natAbs →
      ∀ ι : EmbP p, PotentiallyUnipotent A p ι (D l).toLayer := by
  have hn : 0 < W.Δ.natAbs := Int.natAbs_pos.mpr (by
    have he := (Rational W).isUnit_Δ.ne_zero
    rw [Rational, WeierstrassCurve.map_Δ] at he
    exact fun h => he (by rw [h, map_zero]))
  let B := {p : Nat.Primes // p.val ∣ W.Δ.natAbs}
  have : Finite B := Finite.of_injective (fun p : B =>
      (⟨p.val.val,Nat.lt_succ_of_le (Nat.le_of_dvd hn p.property)⟩ : Fin (W.Δ.natAbs+1)))
    (fun a b hab => Subtype.ext (Subtype.ext (congrArg Fin.val hab)))
  choose A hA using fun p : B => hbad p.val p.property
  obtain ⟨m,hm⟩ := (Set.finite_range A).bddAbove
  refine ⟨m,m,fun l hl p hne hdiv ι => ?_⟩
  let q : B := ⟨p,hdiv⟩
  have hq : A q ≤ m := hm (Set.mem_range_self q)
  obtain ⟨H,hH,hind,T,ht,hnz,hfix⟩ := hA q l (hq.trans hl) hne ι
  obtain ⟨x,rfl⟩ := ((D l).torsion T).mpr ht
  have hx : x ≠ 0 := fun h => hnz (by rw [h,map_zero])
  let : Fact l.val.Prime := ⟨l.property⟩
  refine ⟨H,hH,hind.trans hq,fun s hs hi =>
    inertia_fixed_unipotent (D l) ι hne s hi hx ?_⟩
  exact (D l).inj (((D l).onTorsion _ _).symm.trans (hfix s hs hi))
end LocalDifferent

end SixFields
