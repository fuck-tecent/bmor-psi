import Conjectures.Goldbach.Ogp14SecondUnion14.Residues

open OAI.NumberTheory.Transcendence Arith Local Arith.Prime.PIT WeierstrassCurve Affine FiniteLevel
open ArtinTwo AddSubgroup Matrix
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {prime : Nat.Primes} {ell : ℕ} [he : Fact ell.Prime]

abbrev localEmb (prime : Nat.Primes) := Cyclic.emb prime
abbrev specialPoint (prime : Nat.Primes) := (locRed (localEmb prime)).toAffine.Point

section

variable [(locModel (localEmb prime)).IsElliptic]

abbrev specMap (prime : Nat.Primes) [(locModel (localEmb prime)).IsElliptic] := specialize (localEmb prime)
abbrev finiteIncl (prime : Nat.Primes) := residueIncl (localEmb prime)

lemma torsion_lifts (out : prime.val ∉ badSet ell) (pt : specialPoint prime) (zero : ell • pt = 0) :
    ∃ vec, specMap prime (torsionPoint ell vec) = pt := by
  let sub := torsionBy (specialPoint prime) (ell : ℤ)
  let link : Vec ell → sub := fun vec => ⟨specMap prime (torsionPoint ell vec),
    torsionBy.nsmul_iff.mpr (by rw [← map_nsmul,torsion_zero,map_zero])⟩
  have inj : Function.Injective link := by
    intro left right eq
    exact torsion_inj (specialize_inj (localEmb prime) out _ _
      ((torsion_zero left).trans (torsion_zero right).symm) (congrArg Subtype.val eq))
  have unit : (ell : ResP prime) ≠ 0 := by
    have unit := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (locUnit out)
    rwa [map_natCast] at unit
  have count : Nat.card sub = ell^2 := by
    let _ : (locRed (localEmb prime)).IsElliptic := by
      erw [isElliptic_iff,locRed,WeierstrassCurve.map_Δ]
      exact ((isElliptic_iff _).mp (inferInstance : (locModel (localEmb prime)).IsElliptic)).map _
    simpa only [Int.natAbs_natCast] using WeierstrassCurve.natCard_torsionBy (locRed (localEmb prime))
      (n := (ell : ℤ)) (by rw [Int.cast_natCast]; exact unit)
  let _ : Finite sub := Nat.finite_of_card_ne_zero (by rw [count]; exact pow_ne_zero _ he.out.ne_zero)
  have onto : Function.Surjective link := ((Nat.bijective_iff_injective_and_card link).mpr
    ⟨inj,by rw [count,Nat.card_eq_fintype_card,vec_card]⟩).2
  obtain ⟨vec,eq⟩ := onto ⟨pt,torsionBy.nsmul_iff.mpr zero⟩
  exact ⟨vec,congrArg Subtype.val eq⟩

lemma fixed_specialization (out : prime.val ∉ badSet ell) (pt : geometric.Point)
    (same : galoisAct (Cyclic.F prime) (ell • pt) = ell • pt) :
    galoisAct (Cyclic.F prime) pt = pt ↔ ∃ val, finiteIncl prime val = specMap prime pt := by
  have geo : IsGeoFrob (Cyclic.g prime) prime.val := (exists_geoFrob prime.val).choose_spec
  refine Iff.trans ?_ (residue_fixed (localEmb prime) (Cyclic.g prime) geo pt)
  exact ⟨fun eq => congrArg (specMap prime) eq,
    fun eq => specialize_inj (localEmb prime) out _ _ (by rw [← map_nsmul]; exact same) eq⟩

end

lemma rows_iff (mat : GLQ ell) : fixedRows mat ≠ 0 ↔ ∃ vec : Vec ell, vec ≠ 0 ∧ mat.val.mulVec vec = vec := by
  have eq : (∃ vec : Vec ell, vec ≠ 0 ∧ mat.val.mulVec vec = vec) ↔ (mat.val-1).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    simp only [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]
  rw [eq]
  refine ⟨fun nz => by_contra fun ne => nz (invertible_clear ne),?_⟩
  intro zero
  obtain ⟨row,nz,vanish⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr zero
  have mem : row ∈ good ((mat,0) : Space ell 0) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz,fun vec => ?_,fun idx => Fin.elim0 idx⟩
    change dotProduct row ((mat.val-1).mulVec vec) = 0
    rw [Matrix.dotProduct_mulVec,vanish,zero_dotProduct]
  exact (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨row,mem⟩) : (0 : ℝ) < _).ne'

theorem linear_test (out : prime.val ∉ badSet ell) :
    ell ∣ Nat.card (Pt model prime.val) ↔ fixedRows (linearRep ell (Cyclic.F prime)) ≠ 0 := by
  let _ := locGood (localEmb prime) (fun inside => out (Finset.mem_insert_of_mem inside))
  have fixed (vec : Vec ell) : (linearRep ell (Cyclic.F prime)).val.mulVec vec = vec ↔
      ∃ val, finiteIncl prime val = specMap prime (torsionPoint ell vec) := by
    rw [← torsion_inj.eq_iff,linear_spec]
    exact fixed_specialization out _ (by rw [torsion_zero,map_zero])
  rw [rows_iff]
  constructor
  · intro dvd
    obtain ⟨pt,order⟩ := exists_prime_addOrderOf_dvd_card' ell dvd
    have zero : ell • pt = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp order.dvd
    obtain ⟨vec,eq⟩ := torsion_lifts out (finiteIncl prime pt) (by rw [← map_nsmul,zero,map_zero])
    refine ⟨vec,?_,(fixed vec).mpr ⟨pt,eq.symm⟩⟩
    intro hv
    rw [hv,map_zero,map_zero] at eq
    have hp : pt = 0 := residueIncl_inj _ (eq.symm.trans (map_zero _).symm)
    rw [hp,addOrderOf_zero] at order
    exact he.out.ne_one order.symm
  · rintro ⟨vec,nz,eq⟩
    obtain ⟨pt,lift⟩ := (fixed vec).mp eq
    have zero : ell • pt = 0 := by
      apply residueIncl_inj (localEmb prime)
      change finiteIncl prime (ell • pt) = finiteIncl prime 0
      rw [map_nsmul,lift,← map_nsmul,torsion_zero,map_zero,map_zero]
    have ne : pt ≠ 0 := by
      intro hz
      rw [hz,map_zero] at lift
      apply nz
      apply torsion_inj
      rw [map_zero]
      exact specialize_inj (localEmb prime) out _ _ ((torsion_zero vec).trans (smul_zero _).symm)
        (lift.symm.trans (map_zero _).symm)
    exact (addOrderOf_eq_prime zero ne) ▸ addOrderOf_dvd_natCard pt

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
