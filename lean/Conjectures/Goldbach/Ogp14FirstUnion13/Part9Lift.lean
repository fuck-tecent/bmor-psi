import Conjectures.Goldbach.Ogp14FirstUnion13.Part9Weil

open OAI.NumberTheory.Transcendence Arith
open Artin Artin.Actions ArtinLines IdealCount FiniteLevel Filter
open scoped Classical
noncomputable section
namespace SixFields.Bad
open Artin.DivisionAux WeierstrassCurve Local Polynomial IsLocalRing
variable {p : ℕ} [Fact p.Prime]

lemma lift_root {f : (O p)[X]} (hu : IsUnit f.leadingCoeff) (x : k p)
    (hx : (f.map (residue (O p))).eval x = 0) :
    ∃ y : O p, f.eval y = 0 ∧ residue _ y = x := by
  obtain ⟨a,rfl⟩ := residue_surjective x
  obtain ⟨u,hu⟩ := hu
  have hmon : (f * C (u⁻¹ : (O p)ˣ).val).Monic :=
    monic_mul_C_of_leadingCoeff_mul_eq_one (by rw [←hu,Units.mul_inv])
  obtain ⟨y,hy,hres⟩ := exists_lift_of_monic hmon a (by
    rw [← residue_eq_zero_iff, eval_mul, map_mul, ← eval_map_apply, hx, zero_mul])
  rw [eval_mul,eval_C] at hy
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at hres
  exact ⟨y,(mul_eq_zero.mp hy).resolve_right (Units.ne_zero _),hres⟩

lemma lift_y (E : WeierstrassCurve (O p)) (x : O p) (y : k p)
    (hy : (E.map (residue (O p))).toAffine.Equation (residue _ x) y) :
    ∃ b : O p, E.toAffine.Equation x b ∧ residue _ b = y := by
  let f := Polynomial.X ^ 2 + (C (E.a₁*x+E.a₃) * Polynomial.X +
      C (-(x^3+E.a₂*x^2+E.a₄*x+E.a₆)))
  have hm : f.Monic := monic_X_pow_add (by compute_degree!)
  obtain ⟨b,hb,hres⟩ := lift_root (p := p) (f := f) (by rw [hm.leadingCoeff]; exact isUnit_one) y (by
    rw [Affine.equation_iff] at hy
    simp only [f,Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_mul,
      Polynomial.map_neg,eval_neg,map_C,eval_add,eval_pow,eval_X,eval_mul,eval_C,map_neg,map_add,map_mul,map_pow]
    simp only [WeierstrassCurve.map,toAffine] at hy
    linear_combination hy)
  refine ⟨b,?_,hres⟩
  rw [Affine.equation_iff]
  simp only [f,eval_add,eval_pow,eval_X,eval_mul,eval_C] at hb
  change b^2 + E.a₁*x*b + E.a₃*b = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆
  linear_combination hb

def Residual (E : WeierstrassCurve (k p)) (l : ℕ) :=
  ∃ x y : k p, E.toAffine.Nonsingular x y ∧ (E.ΨSq (l : ℤ)).eval x = 0

lemma lift_smooth (E : WeierstrassCurve (O p)) {l : ℕ} (hl : ¬ p ∣ l)
    (he : Residual (E.map (residue (O p))) l) :
    ∃ a b : O p, E.toAffine.Equation a b ∧
      (E.map (residue (O p))).toAffine.Nonsingular (residue _ a) (residue _ b) ∧
      (E.ΨSq (l : ℤ)).eval a = 0 := by
  obtain ⟨x,y,hn,ht⟩ := he
  rw [map_ΨSq] at ht
  have hu : IsUnit ((l : ℤ) : O p) := by rw [Int.cast_natCast]; exact unit_cast hl
  obtain ⟨a,ha,hr⟩ := lift_root (p := p) (f := E.ΨSq (l : ℤ))
    (by rw [leadingCoeff_ΨSq _ hu.ne_zero]; exact hu.pow 2) x ht
  obtain ⟨b,hb,hr'⟩ := lift_y E a y (by rw [hr]; exact hn.1)
  exact ⟨a,b,hb,by rw [hr,hr']; exact hn,ha⟩

section
variable (E : WeierstrassCurve (K p)) [WeierstrassCurve.IsIntegral (O p) E]

lemma torsion_integral {l : ℕ} (hl : ¬ p ∣ l) (T : E.toAffine.Point)
    (ht : l • T = 0) : ‖T.xCoord‖ ≤ 1 := by
  cases T with
  | zero => simp [Affine.Point.xCoord]
  | some x y h =>
    have he := (eval_ΨSq_eq_zero_iff_zsmul_eq_zero _ h (l : ℤ)).mpr
      (zsmul_fromAffine_eq_zero_iff.mpr ht)
    let f := (integralModel (O p) E).ΨSq (l : ℤ)
    have hev : aeval x f = 0 := by
      rw [aeval_def, ← eval_map]
      unfold f
      rw [← map_ΨSq, ← WeierstrassCurve.baseChange, baseChange_integralModel_eq]
      exact he
    have hu : IsUnit f.leadingCoeff := by
      have hl' : IsUnit ((l : ℤ) : O p) := by rw [Int.cast_natCast]; exact unit_cast hl
      unfold f
      rw [leadingCoeff_ΨSq _ hl'.ne_zero]
      exact hl'.pow 2
    obtain ⟨u,hu⟩ := hu
    have hi := isIntegral_leadingCoeff_smul f x hev
    rw [← hu] at hi
    have hm := hi.smul (↑u⁻¹ : O p)
    rw [smul_smul, Units.inv_mul, one_smul] at hm
    exact valuation_integers.mem_of_integral hm

set_option maxHeartbeats 1000000 in
lemma unique {l : ℕ} (hl : ¬ p ∣ l) {x y a b : O p}
    (ht : E.toAffine.Nonsingular x y) (hu : E.toAffine.Nonsingular a b)
    (ht' : l • Affine.Point.some _ _ ht = 0)
    (hu' : l • Affine.Point.some _ _ hu = 0)
    (he : ((integralModel (O p) E).map (residue (O p))).toAffine.Nonsingular
      (residue _ x) (residue _ y))
    (hx : residue (O p) a = residue _ x) (hy : residue (O p) b = residue _ y) :
    a = x ∧ b = y := by
  let v := NormedField.valuation (K := K p)
  have : WeierstrassCurve.IsIntegral v.valuationSubring E.toAffine :=
    inferInstanceAs (WeierstrassCurve.IsIntegral (O p) E)
  have he' : ((integralModel (O p) E).map (residue (O p))).toAffine.Nonsingular
      (residue _ a) (residue _ b) := by rwa [hx,hy]
  let T : Affine.nonsingularReduction v E.toAffine :=
    ⟨_,(Affine.some_mem_nonsingularReduction_iff v ht x.property).mpr he⟩
  let U : Affine.nonsingularReduction v E.toAffine :=
    ⟨_,(Affine.some_mem_nonsingularReduction_iff v hu a.property).mpr he'⟩
  have e : Affine.nonsingularReductionHom v E.toAffine (U - T) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact (Affine.nonsingularReductionHom_some_of_valuation_le_one v hu a.property he').trans
      ((Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr ⟨hx,hy⟩).trans
        (Affine.nonsingularReductionHom_some_of_valuation_le_one v ht x.property he).symm)
  have htor : l • ((U - T : Affine.nonsingularReduction v E.toAffine) : E.toAffine.Point) = 0 := by
    change l • (Affine.Point.some _ _ hu - Affine.Point.some _ _ ht) = 0
    exact (smul_sub l (Affine.Point.some _ _ hu) (Affine.Point.some _ _ ht)).trans
      (by rw [hu',ht',sub_self])
  have eq := ((Affine.nonsingularReductionHom_eq_zero_iff v _).mp e).resolve_right
    (not_lt.mpr (torsion_integral E hl _ htor))
  obtain ⟨h₁,h₂⟩ := Affine.Point.some.inj (sub_eq_zero.mp
    (show Affine.Point.some _ _ hu - Affine.Point.some _ _ ht = 0 from eq))
  exact ⟨Subtype.ext h₁,Subtype.ext h₂⟩
end

lemma fixed_coords (E : WeierstrassCurve (K p)) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (O p) E] {l : ℕ} (hl : ¬ p ∣ l)
    (he : Residual ((integralModel (O p) E).map (residue (O p))) l) :
    ∃ x y : K p, ∃ h : E.toAffine.Nonsingular x y, l • Affine.Point.some _ _ h = 0 ∧
      ∀ s : GQp p, s ∈ inertia p → E.map s.toRingEquiv.toRingHom = E →
        s x = x ∧ s y = y := by
  obtain ⟨x,y,hxy,hn,ht⟩ := lift_smooth _ hl he
  have heq : (integralModel (O p) E).map (algebraMap (O p) (K p)) = E :=
    baseChange_integralModel_eq _ _
  have h : E.toAffine.Nonsingular x y := by
    apply Affine.equation_iff_nonsingular.mp
    have eh := hxy.map (algebraMap (O p) (K p))
    rw [Affine.map,toAffine,heq] at eh
    exact eh
  have hf : (E.ΨSq (l : ℤ)).eval (x : K p) = 0 := by
    have e := congrArg (algebraMap (O p) (K p)) ht
    rw [map_zero, ← eval_map_apply, ← map_ΨSq, heq] at e
    exact e
  have htor := zsmul_fromAffine_eq_zero_iff.mp
    ((eval_ΨSq_eq_zero_iff_zsmul_eq_zero E h (l : ℤ)).mp hf)
  refine ⟨x,y,h,htor,fun s hs es => ?_⟩
  let g (a : O p) : O p := ⟨s a,by rw [mem_integers,norm_gqp_apply]; exact a.property⟩
  have hr (a : O p) : residue _ (g a) = residue _ a :=
    residue_eq_iff_norm.mpr ((mem_inertia_iff_norm.mp hs) _ a.property)
  have hu : E.toAffine.Nonsingular (g x) (g y) := by
    apply Affine.equation_iff_nonsingular.mp
    have eh := h.left.map s.toRingEquiv.toRingHom
    rw [Affine.map,toAffine,es] at eh
    exact eh
  have hu' : l • Affine.Point.some _ _ hu = 0 := by
    apply zsmul_fromAffine_eq_zero_iff.mp
    apply (eval_ΨSq_eq_zero_iff_zsmul_eq_zero E hu (l : ℤ)).mp
    have e := congrArg s.toRingEquiv.toRingHom hf
    rw [map_zero, ← eval_map_apply, ← map_ΨSq, es] at e
    exact e
  obtain ⟨hx,hy⟩ := unique E hl h hu htor hu' hn (hr x) (hr y)
  exact ⟨congrArg Subtype.val hx,congrArg Subtype.val hy⟩

variable {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]

lemma transfer (ι : qbar →+* K p) (l : Nat.Primes)
    (T : (W.baseChange (K p)).toAffine.Point) (ht : l.val • T = 0) :
    ∃ U : Geo W, extend W ι U = T := by
  let : Fact l.val.Prime := ⟨l.property⟩
  have : (W.baseChange qbar).IsElliptic := DivisionAux.elliptic
  have : (W.baseChange (K p)).IsElliptic := DivisionAux.elliptic
  let A := AddSubgroup.torsionBy (Geo W) (l.val : ℤ)
  let B := AddSubgroup.torsionBy (W.baseChange (K p)).toAffine.Point (l.val : ℤ)
  let f : A → B := fun u => ⟨extend W ι u, by
    apply AddSubgroup.torsionBy.nsmul_iff.mpr
    exact (map_nsmul (extend W ι) l.val u.val).symm.trans
      ((congrArg (extend W ι) (AddSubgroup.torsionBy.nsmul_iff.mp u.property)).trans
        (map_zero _))⟩
  have hi : Function.Injective f :=
    fun _ _ h => Subtype.ext (extend_inj W ι (congrArg Subtype.val h))
  obtain ⟨a⟩ := (W.baseChange qbar).nonempty_basis_torsionBy l.val
    (Nat.cast_ne_zero.mpr l.property.ne_zero)
  obtain ⟨b⟩ := (W.baseChange (K p)).nonempty_basis_torsionBy l.val
    (Nat.cast_ne_zero.mpr l.property.ne_zero)
  let e : B ≃ A := b.equivFun.toEquiv.trans a.equivFun.symm.toEquiv
  have : Finite B := Finite.of_injective _ b.equivFun.injective
  obtain ⟨u,hu⟩ := (Finite.surjective_of_injective (hi.comp e.injective))
    ⟨T,AddSubgroup.torsionBy.nsmul_iff.mpr ht⟩
  exact ⟨e u,congrArg Subtype.val hu⟩

open scoped Padic in
lemma constants (S : Finset (K p)) : ∃ H : Subgroup (GQp p),
    0 < H.relIndex (inertia p) ∧ ∀ s ∈ H, ∀ z ∈ S, s z = z := by
  let L := IntermediateField.adjoin ℚ_[p] (S : Set (K p))
  have : FiniteDimensional ℚ_[p] L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : L.fixingSubgroup.FiniteIndex :=
    ⟨by rw [← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'⟩
  exact ⟨L.fixingSubgroup,by
    change 0 < (L.fixingSubgroup.comap (inertia p).subtype).index
    exact Subgroup.index_pos,fun s hs z hz =>
    (L.mem_fixingSubgroup_iff s).mp hs z (IntermediateField.subset_adjoin _ _ hz)⟩

lemma of_model (p : Nat.Primes) (C : VariableChange (K p.val))
    (E : WeierstrassCurve (K p.val)) [E.IsElliptic] [WeierstrassCurve.IsIntegral (O p.val) E]
    (hc : C • (W.baseChange (K p.val)) = E)
    (he : ∀ l : Nat.Primes, p.val ≠ l.val →
      Residual ((integralModel (O p.val) E).map (residue (O p.val))) l.val) :
    LocalDifferent.FixedPointAt W p := by
  subst E
  let F := W.baseChange (K p.val)
  let E := C • F
  obtain ⟨H,hpos,hfix⟩ := constants (p := p.val)
    {C.u.val,C.r,C.s,C.t,E.a₁,E.a₂,E.a₃,E.a₄,E.a₆}
  refine ⟨H.relIndex (inertia p.val), fun l _ hne ι => ?_⟩
  have hl : ¬ p.val ∣ l.val := fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq p.property l.property).mp h)
  obtain ⟨x,y,h,ht,hxy⟩ := fixed_coords E hl (he l hne)
  let e := Affine.Point.addEquivVariableChange F C
  let T := e (Affine.Point.some _ _ h)
  have ht' : l.val • T = 0 :=
    (map_nsmul e _ _).symm.trans ((congrArg e ht).trans (map_zero _))
  obtain ⟨U,hu⟩ := transfer (W := W) (p := p.val) ι l T ht'
  refine ⟨H,hpos,le_rfl,U,?_,?_,?_⟩
  · apply extend_inj W ι
    exact (map_nsmul (extend W ι) l.val U).trans (by rw [hu,map_zero]; exact ht')
  · intro hn
    have hz : T = 0 := hu.symm.trans (by rw [hn,map_zero]; rfl)
    exact Affine.Point.some_ne_zero h (e.injective (hz.trans (map_zero e).symm))
  intro s hs hi
  have fix := hfix s hs
  have es : E.map s.toRingEquiv.toRingHom = E := by
    ext <;> apply fix <;> simp
  obtain ⟨hx,hy⟩ := hxy s hi es
  have h₁ : s C.u.val = C.u.val := fix _ (by simp)
  have h₂ : s C.r = C.r := fix _ (by simp)
  have h₃ : s C.s = C.s := fix _ (by simp)
  have h₄ : s C.t = C.t := fix _ (by simp)
  apply extend_inj W ι
  have hcomm : extend W ι (act W (resQ ι s) U) =
      extend W s.toRingEquiv.toRingHom (extend W ι U) := by
    cases U with
    | zero => rfl
    | some a b hab =>
      apply Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
      exact ⟨resQ_apply ι s a,resQ_apply ι s b⟩
  rw [hcomm,hu]
  change extend W _ (Affine.Point.equivVariableChange F C (.some x y h)) =
    Affine.Point.equivVariableChange F C (.some x y h)
  rw [Affine.Point.equivVariableChange_some]
  apply Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
  change s _ = _ ∧ s _ = _
  simp only [map_add,map_mul,map_pow,h₁,h₂,h₃,h₄,hx,hy, and_self]

end SixFields.Bad
