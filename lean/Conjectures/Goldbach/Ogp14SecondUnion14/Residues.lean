import Conjectures.Goldbach.Ogp14SecondUnion14.Specialization

open OAI.NumberTheory.Transcendence Arith Local Arith.Prime.PIT WeierstrassCurve Affine FiniteLevel
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {prime : Nat.Primes} (emb : EmbP prime)

lemma rat_lift (coord : ℚ) (small : ‖emb (coord : qbar)‖ ≤ 1) :
    (coord.den : ResP prime) * rho emb (coord : qbar) = coord.num := by
  have eq : (coord.den : locIntegers prime) * smallLift emb (coord : qbar) = coord.num := by
    apply Subtype.ext
    change (coord.den : Qpbar prime.val) * (smallLift emb (coord : qbar) : Qpbar prime.val) = coord.num
    rw [lift_eq emb small,map_ratCast]
    exact_mod_cast coord.den_mul_eq_num
  have mapped := congrArg (IsLocalRing.residue (locIntegers prime)) eq
  rw [map_mul,map_natCast,map_intCast] at mapped
  exact mapped

lemma rat_large (coord : ℚ) (dvd : prime.val ∣ coord.den) : 1 < ‖emb (coord : qbar)‖ := by
  by_contra! small
  have eq := rat_lift emb coord small
  rw [(CharP.cast_eq_zero_iff (ResP prime) prime.val _).mpr dvd,zero_mul] at eq
  have hd := (CharP.intCast_eq_zero_iff (ResP prime) prime.val _).mp eq.symm
  exact prime.property.not_dvd_one (coord.reduced ▸ Nat.dvd_gcd
    (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)) dvd)

lemma rat_small (coord : ℚ) (clear : ¬ prime.val ∣ coord.den) : ‖emb (coord : qbar)‖ ≤ 1 := by
  rw [map_ratCast,← map_ratCast (algebraMap ℚ_[prime.val] (Qpbar prime.val)),norm_algebraMap']
  exact Padic.norm_rat_le_one clear

lemma rat_rho (coord : ℚ) (clear : ¬ prime.val ∣ coord.den) :
    rho emb (coord : qbar) = inclP prime (coord : ZMod prime.val) := by
  have eq := rat_lift emb coord (rat_small emb coord clear)
  have nz : (coord.den : ResP prime) ≠ 0 := mt (CharP.cast_eq_zero_iff _ prime.val _).mp clear
  rw [Rat.cast_def (K := ZMod prime.val),map_div₀,map_intCast,map_natCast]
  exact (eq_div_iff nz).mpr ((mul_comm _ _).trans eq)

def residueIncl : Pt model prime.val →+ (locRed emb).toAffine.Point :=
  (AddEquiv.cast (locRed_eq emb).symm).toAddMonoidHom.comp
    (AddMonoidHom.mk' (Point.mapAlong (W := red model prime.val) (inclP prime) (inclP prime).injective)
      (Point.mapAlong_add _ _))

lemma residueIncl_inj : Function.Injective (residueIncl emb) :=
  (AddEquiv.cast (locRed_eq emb).symm).injective.comp
    (Point.mapAlong_injective (inclP prime) (inclP prime).injective)

lemma residueIncl_some {absc ord : ZMod prime.val} (good : (red model prime.val).Nonsingular absc ord) :
    ∃ proof : (locRed emb).toAffine.Nonsingular (inclP prime absc) (inclP prime ord),
      residueIncl emb (Point.some absc ord good) = Point.some _ _ proof := by
  change ∃ proof, AddEquiv.cast (locRed_eq emb).symm
    (Point.mapAlong (W := red model prime.val) (inclP prime) (inclP prime).injective
      (Point.some absc ord good)) = Point.some (inclP prime absc) (inclP prime ord) proof
  erw [Point.mapAlong_some]
  exact ⟨_,Point.cast_some (locRed_eq emb).symm _⟩

lemma coord_fixed (coord : ResP prime) : coord ^ prime.val = coord ↔ ∃ val, inclP prime val = coord := by
  let _ := ZMod.algebra (ResP prime) prime.val
  have eq := TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (K := ZMod prime.val) coord
  rw [ZMod.card] at eq
  exact eq

lemma residue_range (pt : (locRed emb).toAffine.Point) :
    (match pt with
      | .zero => True
      | .some absc ord _ => absc ^ prime.val = absc ∧ ord ^ prime.val = ord) ↔
    ∃ val, residueIncl emb val = pt := by
  constructor
  · cases pt with
    | zero => exact fun _ => ⟨0,map_zero _⟩
    | some absc ord good =>
      rintro ⟨ha,hb⟩
      obtain ⟨first,rfl⟩ := (coord_fixed absc).mp ha
      obtain ⟨last,rfl⟩ := (coord_fixed ord).mp hb
      have valid : (red model prime.val).Nonsingular first last := by
        apply ((red model prime.val).map_nonsingular (inclP prime).injective first last).mp
        rw [locRed_eq] at good
        exact good
      exact ⟨Point.some _ _ valid,(residueIncl_some emb valid).choose_spec⟩
  · rintro ⟨val,rfl⟩
    cases val with
    | zero => rw [← Point.zero_def,map_zero]; trivial
    | some absc ord good =>
      rw [(residueIncl_some emb good).choose_spec]
      exact ⟨(coord_fixed _).mpr ⟨absc,rfl⟩,(coord_fixed _).mpr ⟨ord,rfl⟩⟩

variable [(locModel emb).IsElliptic]

lemma rational_specialize (disc : (red model prime.val).Δ ≠ 0) (pt : curve.Point) :
    specialize emb (embedRat pt) = residueIncl emb (reduceAt prime.val pt) := by
  cases pt with
  | zero =>
    change specialize emb (embedRat 0) = residueIncl emb 0
    rw [map_zero,map_zero,map_zero]
  | some absc ord proof =>
    rw [embedRat,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,Point.equivBaseChangeSelf_some,
      Point.baseChange,Point.map_some]
    by_cases dvd : prime.val ∣ absc.den
    · erw [specialize_large emb _ (rat_large emb absc dvd)]
      simp only [reduceAt,canonical,ite_eq_left dvd,map_zero]
    · erw [(specialize_small emb _ (rat_small emb absc dvd)).2.choose_spec,
        reduce_some disc proof dvd,(residueIncl_some emb _).choose_spec,Point.some.injEq]
      exact ⟨rat_rho emb absc dvd,rat_rho emb ord (integral_y proof dvd)⟩

lemma residue_fixed (elem : GQp prime.val) (geo : IsGeoFrob elem prime.val) (pt : geometric.Point) :
    specialize emb (galoisAct (resQ emb elem) pt) = specialize emb pt ↔
    ∃ val, residueIncl emb val = specialize emb pt := by
  rw [specialize_action emb elem geo]
  exact residue_range emb _

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
