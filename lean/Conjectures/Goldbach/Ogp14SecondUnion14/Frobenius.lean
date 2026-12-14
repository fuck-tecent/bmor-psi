import Conjectures.Goldbach.Ogp14SecondUnion14.Orders
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T42

open Finset FiniteLevel WeierstrassCurve Affine AddSubgroup TauCeti.Isogeny
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

lemma square_torsion {group : Type} [AddCommGroup group] [Finite group] {ell : ℕ}
    (hell : ell.Prime) (big : ell < Nat.card (nsmulAddMonoidHom (α := group) ell).ker) :
    ell ^ 2 ∣ Nat.card (nsmulAddMonoidHom (α := group) ell).ker ∧ ell ^ 2 ∣ Nat.card group := by
  let _ : Fact ell.Prime := ⟨hell⟩
  let sub := (nsmulAddMonoidHom (α := group) ell).ker
  have hp : IsAddPGroup ell sub := by
    intro elem
    refine ⟨1,?_⟩
    rw [pow_one]
    exact Subtype.ext (show ell • elem.val = 0 from elem.property)
  obtain ⟨power,eq⟩ := IsAddPGroup.iff_card.mp hp
  have hi : 2 ≤ power := by
    by_contra! low
    have one : power ≤ 1 := by omega
    exact big.not_ge (eq.le.trans (by simpa using Nat.pow_le_pow_right hell.pos one))
  have hd : ell^2 ∣ Nat.card sub := by rw [eq]; exact pow_dvd_pow ell hi
  exact ⟨hd, hd.trans sub.card_addSubgroup_dvd_card⟩

set_option maxHeartbeats 900000 in
theorem congruence_of_torsion {field : Type} [Field field] [Fintype field] [DecidableEq field]
    (ec : WeierstrassCurve.Affine field) [ec.IsElliptic]
    {ell : ℕ} (hell : ell.Prime) (unit : (ell : field) ≠ 0)
    (big : ell < Nat.card (nsmulAddMonoidHom (α := ec.Point) ell).ker) :
    Nat.card field ≡ 1 [MOD ell] := by
  let _ : Fact ell.Prime := ⟨hell⟩
  let ext := AlgebraicClosure field
  have hn : (ell : ext) ≠ 0 := by
    rw [← map_natCast (algebraMap field ext)]
    exact (map_ne_zero (algebraMap field ext)).mpr unit
  let sub := (nsmulAddMonoidHom (α := ec.Point) ell).ker
  let tors := torsionBy (ec.baseChange ext).toAffine.Point (ell : ℤ)
  let incl := Point.baseChange (W' := ec) field ext
  let lift := incl.comp (Point.equivBaseChangeSelf ec).toAddMonoidHom
  have inj : Function.Injective lift := (Point.map_injective (W' := ec) (Algebra.ofId field ext)).comp
    (Point.equivBaseChangeSelf ec).injective
  let embed : sub → tors := fun pt => ⟨lift pt.val, torsionBy.nsmul_iff.mpr (by
    rw [← map_nsmul,show ell • pt.val = 0 from pt.property,map_zero])⟩
  have hi : Function.Injective embed := fun _ _ eq => Subtype.ext (inj (congrArg Subtype.val eq))
  have count : Nat.card tors = ell^2 := by
    simpa only [Int.natAbs_natCast] using WeierstrassCurve.natCard_torsionBy (ec.baseChange ext)
      (n := (ell : ℤ)) (by simpa using hn)
  let _ : Finite tors := Nat.finite_of_card_ne_zero (by rw [count]; exact pow_ne_zero _ hell.ne_zero)
  have onto : Function.Surjective embed := by
    apply ((Nat.bijective_iff_injective_and_card embed).mpr ⟨hi,?_⟩).2
    refine le_antisymm (Nat.card_le_card_of_injective _ hi) ?_
    rw [count]
    exact Nat.le_of_dvd Nat.card_pos (square_torsion hell big).1
  have fixed : (Hom.ofIsogeny (baseChangeFrobenius ext ec)).torsionLinearMap ell = LinearMap.id := by
    apply LinearMap.ext
    intro pt
    obtain ⟨src,rfl⟩ := onto pt
    apply Subtype.ext
    rw [Hom.torsionLinearMap_apply,Hom.pointMap_ofIsogeny_baseChangeFrobenius,LinearMap.id_apply]
    exact (Point.map_frobeniusAlgHom_eq_self_iff_mem_range_baseChange ec _).mpr
      ⟨Point.equivBaseChangeSelf ec src.val,rfl⟩
  have det := Hom.det_torsionLinearMap_ofIsogeny_baseChangeFrobenius ec hn
  rw [fixed,LinearMap.det_id] at det
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using det.symm)

def tracePair (bound ell prime : ℕ) :=
  prime ≡ 1 [MOD ell] ∧ ∃ order : ℕ, 0 < order ∧ order ≤ 2*bound + 1 ∧
    ell^2 ∣ order ∧ ((order : ℤ) - ((prime : ℤ) + 1))^2 ≤ 4 * (bound : ℤ)

theorem torsion_trace {prime bound ell : ℕ} [hp : Fact prime.Prime]
    (good : (red model prime).Δ ≠ 0) (le : prime ≤ bound)
    (hell : ell.Prime) (large : 2 < ell)
    (big : ell < Nat.card (nsmulAddMonoidHom (α := Pt model prime) ell).ker) :
    tracePair bound ell prime := by
  let _ : (red model prime).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr good)
  have size : Nat.card (Pt model prime) ≤ 2 * prime + 1 := by
    simpa only [Nat.card_eq_fintype_card,ZMod.card] using
      natCard_point_le_two_mul_natCard_add_one (red model prime)
  have dvd := (square_torsion hell big).2
  have ne : (ell : ZMod prime) ≠ 0 := by
    intro zero
    have eq := (Nat.prime_dvd_prime_iff_eq hp.out hell).mp ((ZMod.natCast_eq_zero_iff _ _).mp zero)
    have small := (Nat.le_of_dvd Nat.card_pos dvd).trans size
    nlinarith
  have congr := congruence_of_torsion (red model prime) hell ne big
  have trace := WeierstrassCurve.hasse_bound (red model prime)
  rw [Nat.card_eq_fintype_card (α := ZMod prime),ZMod.card] at congr trace
  exact ⟨congr,Nat.card (Pt model prime),Nat.card_pos,size.trans (by omega),dvd,trace.trans (by omega)⟩

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
