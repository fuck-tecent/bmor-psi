import Conjectures.Goldbach.Ogp14SecondUnion14.IntegralTorsion

open OAI.NumberTheory.Transcendence Arith Local Arith.Prime.PIT WeierstrassCurve Affine FiniteLevel
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {prime : Nat.Primes} {ell : ℕ} [he : Fact ell.Prime]

abbrev locVal (prime : Nat.Primes) := NormedField.valuation (K := Qpbar prime.val)
abbrev locCurve (emb : EmbP prime) := geometric.map emb
abbrev locIntegers (prime : Nat.Primes) := integers (Qpbar prime.val)

lemma locCurve_eq (emb : EmbP prime) : locCurve emb =
    (model.map (Int.castRingHom (locIntegers prime))).baseChange (Qpbar prime.val) := by
  change ((model.map (Int.castRingHom ℚ)).map (algebraMap ℚ qbar)).map emb =
    (model.map (Int.castRingHom (locIntegers prime))).map (algebraMap _ (Qpbar prime.val))
  simp only [WeierstrassCurve.map_map]
  exact congrArg model.map (RingHom.ext_int _ _)

scoped instance locIntegral (emb : EmbP prime) :
    WeierstrassCurve.IsIntegral (locVal prime).valuationSubring (locCurve emb) :=
  ⟨⟨_,locCurve_eq emb⟩⟩

abbrev locModel (emb : EmbP prime) := integralModel (locVal prime).valuationSubring (locCurve emb)
abbrev locRed (emb : EmbP prime) := (locModel emb).map (IsLocalRing.residue (locIntegers prime))

lemma locModel_eq (emb : EmbP prime) : locModel emb = model.map (Int.castRingHom (locIntegers prime)) :=
  integralModel_eq_of_baseChange_eq (locCurve_eq emb).symm

lemma locRed_eq (emb : EmbP prime) : locRed emb = (red model prime.val).map (inclP prime) := by
  change (locModel emb).map (IsLocalRing.residue (locIntegers prime)) =
    (model.map (Int.castRingHom (ZMod prime.val))).map (inclP prime)
  erw [locModel_eq,WeierstrassCurve.map_map,WeierstrassCurve.map_map]
  exact congrArg model.map (RingHom.ext_int _ _)

lemma locGood (emb : EmbP prime) (out : prime.val ∉ model.Δ.natAbs.primeFactors) :
    (locModel emb).IsElliptic := by
  rw [isElliptic_iff,← IsLocalRing.residue_ne_zero_iff_isUnit,← WeierstrassCurve.map_Δ]
  change (locRed emb).Δ ≠ 0
  rw [locRed_eq,WeierstrassCurve.map_Δ]
  exact (map_ne_zero (inclP prime)).mpr (valid_everywhere prime out).1

lemma locUnit (out : prime.val ∉ badSet ell) : IsUnit (ell : locIntegers prime) := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit,map_natCast]
  change (ell : ResP prime) ≠ 0
  intro eq
  have dvd := (CharP.cast_eq_zero_iff (ResP prime) prime.val ell).mp eq
  exact out (Finset.mem_insert.mpr (.inl ((Nat.prime_dvd_prime_iff_eq prime.property he.out).mp dvd)))

def locMap (emb : EmbP prime) : geometric.Point →+ (locCurve emb).toAffine.Point :=
  AddMonoidHom.mk' (Point.mapAlong emb emb.injective) (Point.mapAlong_add emb emb.injective)

variable (emb : EmbP prime) [(locModel emb).IsElliptic]

def specialize : geometric.Point →+ (locRed emb).toAffine.Point :=
  (Point.reductionHom (locVal prime) (W := locCurve emb)).comp (locMap emb)

theorem specialize_inj (out : prime.val ∉ badSet ell) (left right : geometric.Point)
    (same : ell • left = ell • right) (eq : specialize emb left = specialize emb right) : left = right := by
  apply Point.mapAlong_injective (W := geometric) emb emb.injective
  refine torsion_reduction_inj (locVal prime) (ec := locCurve emb) ell (locUnit out)
    (locMap emb left) (locMap emb right) ?_ eq
  rw [← map_nsmul,← map_nsmul,same]

lemma specialize_large {absc ord : qbar} (good : geometric.Nonsingular absc ord) (large : 1 < ‖emb absc‖) :
    specialize emb (Point.some absc ord good) = 0 := by
  change Point.reductionHom (locVal prime) (Point.mapAlong emb emb.injective (Point.some absc ord good)) = 0
  rw [Point.mapAlong_some]
  exact Point.reductionHom_some_of_one_lt _ _ (NNReal.coe_lt_coe.mp large)

lemma specialize_small {absc ord : qbar} (good : geometric.Nonsingular absc ord) (small : ‖emb absc‖ ≤ 1) :
    ‖emb ord‖ ≤ 1 ∧ ∃ proof : (locRed emb).toAffine.Nonsingular (rho emb absc) (rho emb ord),
      specialize emb (Point.some absc ord good) = Point.some _ _ proof := by
  have lift : (locCurve emb).toAffine.Nonsingular (emb absc) (emb ord) :=
    (geometric.map_nonsingular emb.injective absc ord).mpr good
  have hx : locVal prime (emb absc) ≤ 1 := NNReal.coe_le_coe.mp small
  have hy := valuation_y_le_one_of_valuation_x_le_one (locVal prime) lift.left hx
  have nonsing := (some_mem_nonsingularReduction_iff (locVal prime) lift hx).mp
    (by rw [nonsingularReduction_eq_top]; trivial)
  have fst : smallLift emb absc = ⟨emb absc,(Valuation.mem_valuationSubring_iff _ _).mpr hx⟩ :=
    lift_unique emb rfl
  have snd : smallLift emb ord = ⟨emb ord,(Valuation.mem_valuationSubring_iff _ _).mpr hy⟩ :=
    lift_unique emb rfl
  refine ⟨NNReal.coe_le_coe.mpr hy,?_⟩
  unfold rho
  rw [fst,snd]
  refine ⟨nonsing,?_⟩
  exact Point.reductionHom_some_of_valuation_le_one (locVal prime) lift hx nonsing

lemma specialize_action (elem : GQp prime.val) {power : ℕ} (geo : IsGeoFrob elem power)
    (pt : geometric.Point) : specialize emb (galoisAct (resQ emb elem) pt) = specialize emb pt ↔
      (match specialize emb pt with
        | .zero => True
        | .some absc ord _ => absc ^ power = absc ∧ ord ^ power = ord) := by
  cases pt with
  | zero =>
    simp only [← Point.zero_def,map_zero]
  | some absc ord good =>
    have normEq (coord : qbar) : ‖emb (resQ emb elem coord)‖ = ‖emb coord‖ := by
      rw [resQ_apply,norm_gqp_apply]
    rw [galoisAct,Point.mapEquiv_apply,Point.map_some]
    by_cases small : ‖emb absc‖ ≤ 1
    · obtain ⟨hy,pr,eq⟩ := specialize_small emb good small
      have coord (val : qbar) (hv : ‖emb val‖ ≤ 1) : rho emb (resQ emb elem val) = rho emb val ↔
          rho emb val ^ power = rho emb val := by
        have lift : rho emb (resQ emb elem val) = elem • rho emb val := by
          unfold rho
          change IsLocalRing.residue _ _ = IsLocalRing.residue _ (elem • smallLift emb val)
          congr 1
          apply lift_unique
          rw [coe_action,lift_eq emb hv,resQ_apply]
          rfl
        rw [lift]
        constructor
        · intro fixed
          simpa only [fixed] using geo.res_eq (rho emb val)
        · intro fixed
          apply (MulAction.injective elem⁻¹)
          dsimp only
          rw [inv_smul_smul,geo.inv_res,fixed]
      have small' : ‖emb (resQ emb elem absc)‖ ≤ 1 := (normEq _).le.trans small
      erw [(specialize_small emb _ small').2.choose_spec,eq,Point.some.injEq]
      exact and_congr (coord absc small) (coord ord hy)
    · have high := lt_of_not_ge small
      have high' : 1 < ‖emb (resQ emb elem absc)‖ := high.trans_eq (normEq _).symm
      erw [specialize_large emb _ high',specialize_large emb good high]
      exact iff_true_intro rfl

omit [(locModel emb).IsElliptic] in
theorem inertia_fixes (out : prime.val ∉ badSet ell) (elem : GQp prime.val) (mem : elem ∈ inertia prime.val)
    (pt : geometric.Point) (same : galoisAct (resQ emb elem) (ell • pt) = ell • pt) :
    galoisAct (resQ emb elem) pt = pt := by
  let _ := locGood emb (fun inside => out (Finset.mem_insert_of_mem inside))
  refine specialize_inj emb out _ _ (by rwa [← map_nsmul]) ?_
  rw [specialize_action emb elem (isGeoFrob_one.mpr mem)]
  cases specialize emb pt <;> simp

theorem unramified_affine (out : prime.val ∉ badSet ell) (pt : curve.Point) :
    CleanAt (affineRep ell pt) prime := by
  intro place elem mem
  apply aff_ext
  · change linearRep ell (resQ place elem) = 1
    apply Units.ext
    apply Matrix.mulVec_injective
    funext vec
    apply torsion_inj
    rw [linear_spec,Units.val_one,Matrix.one_mulVec]
    apply inertia_fixes place out elem mem
    rw [torsion_zero,map_zero]
  · change difference ell pt (resQ place elem) = 0
    apply torsion_inj
    rw [difference_spec,map_zero,sub_eq_zero]
    apply inertia_fixes place out elem mem
    rw [division_spec,act_fixed]

def FrobeniusTests : Prop := ∀ ell : ℕ, ∀ [Fact ell.Prime], ∀ prime : Nat.Primes,
  prime.val ∉ badSet ell →
  (ell ∣ Nat.card (Pt model prime.val) ↔ fixedRows (linearRep ell (Cyclic.F prime)) ≠ 0) ∧
  ∀ pt, FailsAt pt ell prime ↔ obstructed (affineRep ell pt (Cyclic.F prime))

theorem reduction_of_tests (tests : FrobeniusTests) : GoodReduction :=
  ⟨fun _ _ _ out => unramified_affine out,fun ell _ prime out => (tests ell prime out).1,
    fun ell _ prime out => (tests ell prime out).2⟩

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
