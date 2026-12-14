import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk027

-- FaltReciprocalTorusNormalized
section
namespace DotFaltGraphSaturation
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltActualAntidiagonal
open DotFaltAuxiliarySection DotFaltActualInfinityJet
variable {R : Type*} [CommRing R]
noncomputable def normalizedRecipNumerator (g A B : ℕ) (c u a u' a' : R)
    (P : FourPoly) : R :=
  bothInfinityNumerator g A B u a u' a' c P.support (fun j => (P.coeff j : R))
    (fun j => j 0) (fun j => j 1) (fun j => j 2) (fun j => j 3)
theorem normalizedRecipNumerator_map {S : Type*} [CommRing S] (f : R →+* S)
    (g A B : ℕ) (c u a u' a' : R) (P : FourPoly) :
    f (normalizedRecipNumerator g A B c u a u' a' P) =
      normalizedRecipNumerator g A B (f c) (f u) (f a) (f u') (f a') P := by
  simp only [normalizedRecipNumerator,bothInfinityNumerator,map_sum,map_mul,map_pow,map_add,map_one,map_intCast]
theorem reciprocal_torus_full_normalized [Algebra ℚ R] {g A B : ℕ}
    (c : ℚ) (v : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator c v ∈ (affineAntidiagonalIdeal g c)^m)
    (u u' : Rˣ) (a a' : R)
    (h : a^2=(u:R)+algebraMap ℚ R c*(u:R)^(2*g+2))
    (h' : a'^2=(u':R)+algebraMap ℚ R c*(u':R)^(2*g+2)) :
    let s := 1+algebraMap ℚ R c*secantSum (2*g+2) (u:R) (u':R)
    (a'+a)^m ∣ s^m * normalizedRecipNumerator g A B (algebraMap ℚ R c)
      (u:R) a (u':R) a' (freeColumnNumerator v) := by
  intro s
  let P := freeColumnNumerator v
  let x : R := ↑(u⁻¹)
  let z : R := ↑(u'⁻¹)
  have h₁ : a^2 = (u:R)*(1+algebraMap ℚ R c*(u:R)^(2*g+1)) := by
    rw [h,pow_succ]
    ring
  have h₂ : a'^2 = (u':R)*(1+algebraMap ℚ R c*(u':R)^(2*g+1)) := by
    rw [h',pow_succ]
    ring
  obtain ⟨hA,hB⟩ := freeColumnNumerator_support v
  have hAA (j) (hj : j ∈ P.support) : 2*j 0+(2*g+1)*j 1 ≤ A := by
    have h₀ := hA j hj
    rw [exponentWeight,Fin.sum_univ_four] at h₀
    change 2*j 0+(2*g+1)*j 1+0*j 2+0*j 3 ≤ A at h₀
    simpa only [zero_mul,add_zero] using h₀
  have hBB (j) (hj : j ∈ P.support) : 2*j 2+(2*g+1)*j 3 ≤ B := by
    have h₀ := hB j hj
    rw [exponentWeight,Fin.sum_univ_four] at h₀
    change 0*j 0+0*j 1+2*j 2+(2*g+1)*j 3 ≤ B at h₀
    simpa only [zero_mul,zero_add] using h₀
  have hEval : normalizedRecipNumerator g A B (algebraMap ℚ R c) (u:R) a (u':R) a' P =
      (a^A*a'^B)*evalFour (![x,a*x^(g+1),z,a'*z^(g+1)] : Fin 4 → R) P := by
    rw [evalFour_support]
    exact bothInfinityNumerator_eq_affine g A B _ _ x a _ z a'
      (Units.mul_inv u) (Units.mul_inv u') h₁ h₂ _ _ _ _ _ _ hAA hBB
  have hd := reciprocal_torus_full_dvd c v m hN u u' a a' h h'
  rw [hEval,mul_left_comm]
  exact dvd_mul_of_dvd_right hd _
end DotFaltGraphSaturation
end

-- FaltReciprocalFieldModel
section
open scoped Padic
open Polynomial
namespace DotFaltGraphSaturation
noncomputable section
variable {p : ℕ} [Fact (Nat.Prime p)]
abbrev FieldOrdBase (p m : ℕ) [Fact (Nat.Prime p)] := OrdBase ℚ_[p] m
def fieldC (m : ℕ) (c : ℤ_[p]) : FieldOrdBase p m :=
  ordScalar m (algebraMap ℤ_[p] ℚ_[p] c)
abbrev FieldRecipPair (m d : ℕ) (c : ℤ_[p]) :=
  RecipPair d (fieldC m c) (X : FieldOrdBase p m) (ordW ℚ_[p] m-X)
private theorem reciprocalRelation_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (d : ℕ) (c v : A) :
    (reciprocalRelation d c v).map f = reciprocalRelation d (f c) (f v) := by
  simp [reciprocalRelation,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow]
theorem fieldQ1_eq (m d : ℕ) (c : ℤ_[p]) :
    (recipQ1 m d c).map (padicOrdChange m) =
      reciprocalRelation d (fieldC m c) (X : FieldOrdBase p m) := by
  change (reciprocalRelation d (ordScalar m c) (X:OrdBase ℤ_[p] m)).map _ = _
  rw [reciprocalRelation_map]
  simp [padicOrdChange,fieldC]
def firstFieldMap (m d : ℕ) (c : ℤ_[p]) :
    AdjoinRoot (recipQ1 m d c) →+*
       AdjoinRoot (reciprocalRelation d (fieldC m c) (X : FieldOrdBase p m)) :=
  AdjoinRoot.map _ _ _ (dvd_of_eq (fieldQ1_eq m d c).symm)
theorem fieldQ2_eq (m d : ℕ) (c : ℤ_[p]) :
    (recipQ2 m d c).map (firstFieldMap m d c) =
      let f := AdjoinRoot.of (reciprocalRelation d (fieldC m c) (X : FieldOrdBase p m))
      reciprocalRelation d (f (fieldC m c)) (f (ordW ℚ_[p] m-X)) := by
  let f := AdjoinRoot.of (recipQ1 m d c)
  change (reciprocalRelation d (f (ordScalar m c)) (f (ordW ℤ_[p] m-X))).map _ = _
  have hOf (b : OrdBase ℤ_[p] m) :
      firstFieldMap m d c (f b) =
        AdjoinRoot.of (reciprocalRelation d (fieldC m c) (X : FieldOrdBase p m))
          (padicOrdChange m b) := by
    exact AdjoinRoot.map_of _ _ _ _ _
  rw [reciprocalRelation_map,hOf,hOf]
  simp only [padicOrdChange,ordMap_scalar, map_sub,ordMap_W,ordMap_X,fieldC]
def bothFieldMap (m d : ℕ) (c : ℤ_[p]) : RecipModel m d c →+* FieldRecipPair m d c :=
  AdjoinRoot.map _ _ _ (dvd_of_eq (fieldQ2_eq m d c).symm)
private theorem firstFieldMap_inj_clear (m d : ℕ) (hd : 1 < d) (c : ℤ_[p]) :
    Function.Injective (firstFieldMap m d c) ∧
      ClearsPowers (firstFieldMap m d c) (AdjoinRoot.of (recipQ1 m d c) (ordScalar m (p:ℤ_[p]))) := by
  have hh := fieldQ1_eq m d c
  let q := recipQ1 m d c
  let f := padicOrdChange (p:=p) m
  have hBase := ordMap_inj (algebraMap ℤ_[p] ℚ_[p])
    (IsFractionRing.injective ℤ_[p] ℚ_[p]) m
  have hClear := ordMap_clears _ (p:ℤ_[p]) padic_clears_powers m
  let result (Q : (FieldOrdBase p m)[X]) (hQ : q.map f = Q) :
      Function.Injective (AdjoinRoot.map f q Q (dvd_of_eq hQ.symm)) ∧
      ClearsPowers (AdjoinRoot.map f q Q (dvd_of_eq hQ.symm)) (AdjoinRoot.of q (ordScalar m (p:ℤ_[p]))) := by
    subst Q
    exact ⟨adjoinRoot_map_inj_of_clears _ hBase _ hClear _ (recipFirst_p_regular m d hd c),
      clears_adjoinRoot _ _ hClear _⟩
  exact result _ hh
theorem bothFieldMap_inj (m d : ℕ) (hd : 1 < d) (c : ℤ_[p]) :
    Function.Injective (bothFieldMap m d c) := by
  obtain ⟨hI,hC⟩ := firstFieldMap_inj_clear m d hd c
  let q := recipQ2 m d c
  let f := firstFieldMap m d c
  let result (Q : _[X]) (hQ : q.map f = Q) :
      Function.Injective (AdjoinRoot.map f q Q (dvd_of_eq hQ.symm)) := by
    subst Q
    exact adjoinRoot_map_inj_of_clears _ hI _ hC _ (recipBoth_p_regular m d hd c)
  exact result _ (fieldQ2_eq m d c)
theorem field_overlap_inj (m d : ℕ) (hd : 1 < d) (c : ℤ_[p]) (hc : c ≠ 0) :
    let C := fieldC m c
    let v := (X : FieldOrdBase p m)
    let w := ordW ℚ_[p] m-X
    Function.Injective (algebraMap (FieldRecipPair m d c)
      (Localization.Away (recipPairU₁ d C v w*recipPairU₂ d C v w))) := by
  have hu : IsUnit (algebraMap ℤ_[p] ℚ_[p] c) := isUnit_iff_ne_zero.mpr (PadicInt.coe_ne_zero.mpr hc)
  exact recip_pair_overlap_injective d hd _ _ _ (hu.map (ordScalar m))
    (ord_left_regular m) (ord_right_regular m)
abbrev FieldRecipTorus (m d : ℕ) (c : ℤ_[p]) :=
  Localization.Away (recipPairU₁ d (fieldC m c) (X : FieldOrdBase p m) (ordW ℚ_[p] m-X) *
    recipPairU₂ d (fieldC m c) (X : FieldOrdBase p m) (ordW ℚ_[p] m-X))
def recipToTorus (m d : ℕ) (c : ℤ_[p]) : RecipModel m d c →+* FieldRecipTorus m d c :=
  (algebraMap (FieldRecipPair m d c) (FieldRecipTorus m d c)).comp (bothFieldMap m d c)
theorem recipToTorus_injective (m d : ℕ) (hd : 1 < d) (c : ℤ_[p]) (hc : c ≠ 0) :
    Function.Injective (recipToTorus m d c) := by
  intro x y h
  apply bothFieldMap_inj m d hd c
  apply field_overlap_inj m d hd c hc
  exact h
end
end DotFaltGraphSaturation
end

-- FaltReciprocalNormalizedDescent
section
namespace DotFaltGraphSaturation
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {R K : Type*} [CommRing R] [CommRing K] [Algebra ℚ K]
theorem normalized_reciprocal_nilpotent_descent {g A B : ℕ}
    (F : R →+* K) (hF : Function.Injective F) (c : ℤ)
    (v : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) v ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (u a u' a' : R)
    (hunit : IsUnit (F u)) (hunit' : IsUnit (F u'))
    (h : a^2=u+(c:R)*u^(2*g+2)) (h' : a'^2=u'+(c:R)*u'^(2*g+2))
    (hnil : (a'+a)^m=0) :
    (1+(c:R)*secantSum (2*g+2) u u')^m *
      normalizedRecipNumerator g A B (c:R) u a u' a' (freeColumnNumerator v) = 0 := by
  obtain ⟨U,hU⟩ := hunit
  obtain ⟨U',hU'⟩ := hunit'
  have hK : (F a)^2=(U:K)+algebraMap ℚ K (c:ℚ)*(U:K)^(2*g+2) := by
    rw [hU]
    simpa only [map_pow,map_add,map_mul,map_intCast] using congrArg F h
  have hK' : (F a')^2=(U':K)+algebraMap ℚ K (c:ℚ)*(U':K)^(2*g+2) := by
    rw [hU']
    simpa only [map_pow,map_add,map_mul,map_intCast] using congrArg F h'
  have hd := reciprocal_torus_full_normalized (c:ℚ) v m hN U U' (F a) (F a') hK hK'
  have h0 : (F a'+F a)^m=0 := by rw [←map_add,←map_pow,hnil,map_zero]
  rw [h0,zero_dvd_iff] at hd
  have hsec : F (secantSum (2*g+2) u u') = secantSum (2*g+2) (F u) (F u') := by
    simp [secantSum]
  apply hF
  simpa only [map_zero,map_mul,map_pow,map_add,map_one,normalizedRecipNumerator_map,
    map_intCast,hU,hU',hsec] using hd
end DotFaltGraphSaturation
end

-- FaltReciprocalActualSaturation
section
open scoped Padic
open Polynomial
namespace DotFaltGraphSaturation
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {p : ℕ} [Fact (Nat.Prime p)] {S : Type*} [CommRing S] [Algebra ℤ_[p] S]
set_option maxHeartbeats 2500000 in
theorem auxiliary_reciprocal_nilpotent {g A B : ℕ}
    (c : ℤ) (hc : (c:ℤ_[p]) ≠ 0)
    (v : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) v ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (u a u' a' : S)
    (h : a^2=u+(c:S)*u^(2*g+2)) (h' : a'^2=u'+(c:S)*u'^(2*g+2))
    (hn : (a'+a)^m=0) :
    (1+(c:S)*secantSum (2*g+2) u u')^m *
      normalizedRecipNumerator g A B (c:S) u a u' a' (freeColumnNumerator v) = 0 := by
  let d := 2*g+2
  have hd : 1 < d := by omega
  let C₀ : ℤ_[p] := c
  let Q := recipQ1 m d C₀
  let Q' := recipQ2 m d C₀
  let D := RecipModel m d C₀
  let f := AdjoinRoot.of Q
  let f' : AdjoinRoot Q →+* D := AdjoinRoot.of Q'
  let f₀ : OrdBase ℤ_[p] m →+* D := f'.comp f
  let U : D := f' (AdjoinRoot.root Q)
  let U' : D := AdjoinRoot.root Q'
  let V : D := f₀ X
  let V' : D := f₀ (ordW ℤ_[p] m-X)
  have hD : V^2=U+(c:D)*U^d := by
    have hh := reciprocal_relation_eq d (ordScalar m C₀) (X:OrdBase ℤ_[p] m)
    change f ((X:OrdBase ℤ_[p] m)^2) =
      AdjoinRoot.root Q+f (ordScalar m C₀)*(AdjoinRoot.root Q)^d at hh
    have hconst : ordScalar m C₀ = (c:OrdBase ℤ_[p] m) := by
      change ordScalar m (c:ℤ_[p])=_
      exact map_intCast (ordScalar m) c
    rw [hconst] at hh
    simpa only [map_pow,map_add,map_mul,map_intCast,U,V,f₀,RingHom.comp_apply] using congrArg f' hh
  have hD' : V'^2=U'+(c:D)*U'^d := by
    have hh := reciprocal_relation_eq d (f (ordScalar m C₀)) (f (ordW ℤ_[p] m-X))
    change f' ((f (ordW ℤ_[p] m-X))^2) = U'+f' (f (ordScalar m C₀))*U'^d at hh
    have hconst : f' (f (ordScalar m C₀))=(c:D) := by
      change (f'.comp (f.comp (ordScalar m))) (c:ℤ_[p])=_
      exact map_intCast _ c
    simpa only [hconst,map_pow,V',f₀,RingHom.comp_apply] using hh
  have hWD : (V'+V)^m=0 := by
    have he : V'+V=f₀ (ordW ℤ_[p] m) := by
      simp [V',V,map_sub]
    rw [he,←map_pow,ordW_pow,map_zero]
  let B₀ := FieldRecipPair m d C₀
  let w₀ : FieldOrdBase p m := ordW ℚ_[p] m-X
  let c₀ := fieldC m C₀
  let b₁ : B₀ := recipPairU₁ d c₀ X w₀
  let b₂ : B₀ := recipPairU₂ d c₀ X w₀
  let L := FieldRecipTorus m d C₀
  let F' := bothFieldMap m d C₀
  let F : D →+* L := recipToTorus m d C₀
  have hF : Function.Injective F := recipToTorus_injective m d hd C₀ hc
  have hU₀ : F' U=b₁ := by
    calc
      _ = AdjoinRoot.of _ (firstFieldMap m d C₀ (AdjoinRoot.root Q)) :=
        AdjoinRoot.map_of _ _ _ _ _
      _ = _ := congrArg (AdjoinRoot.of _)
        (AdjoinRoot.map_root (padicOrdChange m) Q _ _)
  have hU₀' : F' U'=b₂ := by
    simp [F',U',Q',bothFieldMap,b₂,recipPairU₂,c₀,w₀]
  have hUU : IsUnit (F U) := by
    change IsUnit ((algebraMap B₀ L) (F' U))
    rw [hU₀]
    exact IsLocalization.Away.isUnit_of_dvd (S:=L) (b₁*b₂) (dvd_mul_right b₁ b₂)
  have hUU' : IsUnit (F U') := by
    change IsUnit ((algebraMap B₀ L) (F' U'))
    rw [hU₀']
    exact IsLocalization.Away.isUnit_of_dvd (S:=L) (b₁*b₂) (dvd_mul_left b₂ b₁)
  have hz := normalized_reciprocal_nilpotent_descent F hF c v m hN U V U' V' hUU hUU'
    hD hD' hWD
  let W := a'+a
  let H := truncLift (algebraMap ℤ_[p] S) W m hn
  let E₀ : OrdBase ℤ_[p] m →+* S := Polynomial.eval₂RingHom H a
  have hva : E₀ X=a := by simp [E₀]
  have hwa : E₀ (ordW ℤ_[p] m)=W := by simp [E₀,ordW,H,truncLift]
  have hca : E₀ (ordScalar m C₀)=(c:S) := by
    change (E₀.comp (ordScalar m)) (c:ℤ_[p])=_
    exact map_intCast _ c
  have hE₁ : Q.eval₂ E₀ u = 0 := by
    change (reciprocalRelation d (ordScalar m C₀) (X : OrdBase ℤ_[p] m)).eval₂ E₀ u = 0
    simp only [reciprocalRelation,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
      map_pow,hva,hca]
    linear_combination -h
  let E₁ := AdjoinRoot.lift E₀ u hE₁
  have hE₁of (b : OrdBase ℤ_[p] m) : E₁ (f b)=E₀ b := AdjoinRoot.lift_of _
  have hE₂ : Q'.eval₂ E₁ u' = 0 := by
    change (reciprocalRelation d (f (ordScalar m C₀)) (f (ordW ℤ_[p] m-X))).eval₂ E₁ u' = 0
    simp only [reciprocalRelation,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
      map_pow,hE₁of,hca,map_sub,hwa,hva,W,add_sub_cancel_right]
    linear_combination -h'
  let E : D →+* S := AdjoinRoot.lift E₁ u' hE₂
  have hEof (b : AdjoinRoot Q) : E (f' b)=E₁ b := AdjoinRoot.lift_of _
  have heU : E U=u := (hEof _).trans (AdjoinRoot.lift_root _)
  have heU' : E U'=u' := AdjoinRoot.lift_root _
  have heV : E V=a := (hEof _).trans ((hE₁of _).trans hva)
  have heV' : E V'=a' := by
    rw [show E V'=E₀ (ordW ℤ_[p] m-X) from (hEof _).trans (hE₁of _),
      map_sub,hwa,hva]
    dsimp [W]
    abel
  have heSec : E (secantSum d U U') = secantSum d u u' := by simp [secantSum,heU,heU']
  have hh := congrArg E hz
  change E ((1+(c:D)*secantSum d U U')^m *
      normalizedRecipNumerator g A B (c:D) U V U' V' (freeColumnNumerator v))=E 0 at hh
  simpa only [map_mul,map_pow,map_add,map_one,map_intCast,map_zero,heSec,
    normalizedRecipNumerator_map,heU,heU',heV,heV'] using hh
end DotFaltGraphSaturation
end

-- FaltReciprocalActualDvd
section
open scoped Padic
namespace DotFaltGraphSaturation
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {p : ℕ} [Fact (Nat.Prime p)] {S : Type*} [CommRing S] [Algebra ℤ_[p] S]
theorem auxiliary_reciprocal_dvd {g A B : ℕ}
    (c : ℤ) (hc : (c:ℤ_[p]) ≠ 0)
    (v : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) v ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (u a u' a' : S)
    (h : a^2=u+(c:S)*u^(2*g+2)) (h' : a'^2=u'+(c:S)*u'^(2*g+2)) :
    (a'+a)^m ∣ (1+(c:S)*secantSum (2*g+2) u u')^m *
      normalizedRecipNumerator g A B (c:S) u a u' a' (freeColumnNumerator v) := by
  let I : Ideal S := Ideal.span ({(a'+a)^m} : Set S)
  let f := Ideal.Quotient.mk I
  have hw : (f a'+f a)^m = 0 := by
    rw [←map_add,←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hz := auxiliary_reciprocal_nilpotent c hc v m hN (f u) (f a) (f u') (f a')
    (by simpa only [map_pow,map_add,map_mul,map_intCast] using congrArg f h)
    (by simpa only [map_pow,map_add,map_mul,map_intCast] using congrArg f h') hw
  have hsec : f (secantSum (2*g+2) u u') = secantSum (2*g+2) (f u) (f u') := by simp [secantSum]
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f ((1+(c:S)*secantSum (2*g+2) u u')^m *
      normalizedRecipNumerator g A B (c:S) u a u' a' (freeColumnNumerator v))=0
  rw [map_mul,map_pow,map_add,map_one,map_mul,map_intCast,hsec,
    normalizedRecipNumerator_map,map_intCast]
  exact hz
end DotFaltGraphSaturation
end

-- FaltPadicIntegralFullGraphBound
section
open scoped Padic
namespace DotFaltRothLeadingCoefficient
open MvPowerSeries
theorem padic_integral_full_graph_bound {p : ℕ} [Fact (Nat.Prime p)]
    (U τ S : MvPowerSeries (Fin 2) ℤ_[p]) (J : Fin 2 →₀ ℕ) (m : ℕ)
    (hU : constantCoeff U ≠ 0) (hτ : constantCoeff τ ≠ 0)
    (hS : coeff J S ≠ 0)
    (hJ : ∀ I ≤ J, I ≠ J → coeff I S = 0)
    (hdiv : τ^m ∣ U^m*S) :
    ‖constantCoeff U‖^m * ‖coeff J S‖ ≤ ‖constantCoeff τ‖^m := by
  let e : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  let M := MvPowerSeries.map (σ:=Fin 2) e
  obtain ⟨G,hG⟩ := hdiv
  have hProd : (M U)^m * M S = (M τ)^m * M G := by
    simpa only [map_mul,map_pow] using congrArg M hG
  have ht : constantCoeff (M τ) ≠ 0 := by
    change constantCoeff (MvPowerSeries.map e τ) ≠ 0
    rw [constantCoeff_map]
    exact PadicInt.coe_ne_zero.mpr hτ
  have hu : constantCoeff ((M U)^m) ≠ 0 := by
    rw [map_pow]
    change constantCoeff (MvPowerSeries.map e U)^m ≠ 0
    rw [constantCoeff_map]
    exact pow_ne_zero _ (PadicInt.coe_ne_zero.mpr hU)
  have hs : coeff J (M S) ≠ 0 := by
    change coeff J (MvPowerSeries.map e S) ≠ 0
    rw [coeff_map]
    exact PadicInt.coe_ne_zero.mpr hS
  have hsmall : ∀ I ≤ J, I ≠ J → coeff I (M S) = 0 := by
    intro I hI hi
    change coeff I (MvPowerSeries.map e S) = 0
    rw [coeff_map,hJ I hI hi,map_zero]
  have hbound : ‖coeff J (M G)‖ ≤ 1 := by
    change ‖coeff J (MvPowerSeries.map e G)‖ ≤ 1
    rw [coeff_map]
    change ‖((coeff J G : ℤ_[p]) : ℚ_[p])‖ ≤ 1
    rw [PadicInt.norm_coe]
    exact PadicInt.norm_le_one _
  have h := minimal_jet_full_graph_norm_bound ((M U)^m) (M S) (M τ) (M G)
    J m ht hs hsmall hProd hu 1 hbound
  rw [map_pow, norm_pow,mul_one] at h
  change ‖constantCoeff (MvPowerSeries.map e U)‖^m *
    ‖coeff J (MvPowerSeries.map e S)‖ ≤ ‖constantCoeff (MvPowerSeries.map e τ)‖^m at h
  simpa only [constantCoeff_map, coeff_map, e, PadicInt.Coe.ringHom_apply, PadicInt.norm_coe] using h
end DotFaltRothLeadingCoefficient
end

-- FaltPadicFullReciprocalNorm
section
open scoped Padic BigOperators
namespace DotFaltGraphSaturation
open DotFaltRothLeadingCoefficient DotFaltIntegralJet DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem reciprocal_complement_unit (d : ℕ) (hd : 1 < d) (c x z : ℤ_[p])
    (hx : ‖x‖ < 1) (hz : ‖z‖ < 1) :
    IsUnit (1+c*secantSum d x z) := by
  let I := IsLocalRing.maximalIdeal ℤ_[p]
  have hxm : x ∈ I := PadicInt.mem_nonunits.mpr hx
  have hzm : z ∈ I := PadicInt.mem_nonunits.mpr hz
  have hs : secantSum d x z ∈ I := by
    unfold secantSum
    apply I.sum_mem
    intro i _
    by_cases hi : i=0
    · subst i
      have he : d-1 = (d-2)+1 := by omega
      rw [pow_zero,one_mul,Nat.sub_zero,he,pow_succ]
      exact I.mul_mem_left _ hxm
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [pow_succ,mul_assoc]
      exact I.mul_mem_left _ (I.mul_mem_right _ hzm)
  have h := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-(c*secantSum d x z))
    (show -(c*secantSum d x z) ∈ I from I.neg_mem (I.mul_mem_left _ hs))
  simpa only [sub_neg_eq_add] using h
theorem padic_full_recip_norm {g A B : ℕ}
    (c : ℤ) (hc : (c:ℤ_[p]) ≠ 0)
    (v : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) v ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (u a u' a' : (MvPowerSeries (Fin 2) ℤ_[p]))
    (h : a^2=u+(c:(MvPowerSeries (Fin 2) ℤ_[p]))*u^(2*g+2)) (h' : a'^2=u'+(c:(MvPowerSeries (Fin 2) ℤ_[p]))*u'^(2*g+2))
    (hu : ‖MvPowerSeries.constantCoeff u‖ < 1) (hu' : ‖MvPowerSeries.constantCoeff u'‖ < 1)
    (hδ : MvPowerSeries.constantCoeff (a'+a) ≠ 0)
    (N : (MvPowerSeries (Fin 2) ℤ_[p]))
    (hDef : N=normalizedRecipNumerator g A B (c:(MvPowerSeries (Fin 2) ℤ_[p])) u a u' a' (freeColumnNumerator v))
    (J : Fin 2 →₀ ℕ) (hne : MvPowerSeries.coeff J N ≠ 0)
    (hmin : ∀ I ≤ J, I ≠ J → MvPowerSeries.coeff I N=0) :
    ‖MvPowerSeries.coeff J N‖ ≤ ‖MvPowerSeries.constantCoeff (a'+a)‖^m := by
  let d := 2*g+2
  let s : (MvPowerSeries (Fin 2) ℤ_[p]) := 1+(c:(MvPowerSeries (Fin 2) ℤ_[p]))*secantSum d u u'
  have hs : IsUnit (MvPowerSeries.constantCoeff s) := by
    simpa [s,secantSum] using
      reciprocal_complement_unit d (by omega) (c:ℤ_[p])
        (MvPowerSeries.constantCoeff u) (MvPowerSeries.constantCoeff u') hu hu'
  have hdiv : (a'+a)^m ∣ s^m*N := by
    rw [hDef]
    exact auxiliary_reciprocal_dvd c hc v m hN u a u' a' h h'
  have hb := padic_integral_full_graph_bound s (a'+a) N J m hs.ne_zero hδ hne hmin hdiv
  rcases hs with ⟨k,hk⟩
  rw [←hk,PadicInt.norm_units,one_pow,one_mul] at hb
  exact hb
end DotFaltGraphSaturation
end

-- FaltNormalizedRescaledMinimal
section
namespace DotFaltRothLeadingCoefficient
open MvPowerSeries
variable {R K : Type*} [CommRing R] [Field K]
theorem normalized_rescaled_minimal_coeff (f : R →+* K) (hf : Function.Injective f)
    (P S U : MvPowerSeries (Fin 2) K) (N : MvPowerSeries (Fin 2) R)
    (l r : K) (hl : l≠0) (hr : r≠0) (hU : constantCoeff U≠0)
    (hscale : ∀ I, coeff I S=l^(I 0)*r^(I 1)*coeff I P)
    (hN : MvPowerSeries.map f N=U*S)
    (J : Fin 2 →₀ ℕ) (hJ : coeff J P≠0)
    (hmin : ∀ I ≤ J, I≠J → coeff I P=0) :
    coeff J N≠0 ∧ (∀ I ≤ J, I≠J → coeff I N=0) ∧
      f (coeff J N)=constantCoeff U*l^(J 0)*r^(J 1)*coeff J P := by
  have hJS : coeff J S ≠ 0 := by
    rw [hscale]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ hr)) hJ
  have hS : ∀ I ≤ J, I≠J → coeff I S=0 := by
    intro I hI hIJ
    rw [hscale,hmin I hI hIJ,mul_zero]
  have hprod := rectangular_minimal_mul_unit U S J (isUnit_iff_ne_zero.mpr hU) hJS hS
  have hcoeff (I : Fin 2 →₀ ℕ) : f (coeff I N)=coeff I (U*S) := by rw [←coeff_map,hN]
  refine ⟨?_,?_,?_⟩
  · intro hz
    have h0 := hcoeff J
    rw [hz,map_zero] at h0
    exact hprod.1 h0.symm
  · intro I hi hij
    apply hf
    rw [hcoeff,map_zero,hprod.2 I hi hij]
  · rw [hcoeff,coeff_mul_of_rectangular_minimal _ _ J hS,hscale]
    ring
end DotFaltRothLeadingCoefficient
end

-- FaltReciprocalTwoArcs
section
namespace DotFaltIntegralJet
open DotFaltGraphSaturation DotFaltActualInfinityJet DotFaltAuxiliarySection DotFaltRothLeadingCoefficient
variable {R K : Type*} [CommRing R] [Field K] [CharZero K]
noncomputable def twoRecipArcs (g : ℕ) (c u a u' a' : R) :
    Fin 4 → MvPowerSeries (Fin 2) R :=
  ![leftAffineLift (recipArcU g c u),leftAffineLift (recipArcV g c u a),
    rightAffineLift (recipArcU g c u'),rightAffineLift (recipArcV g c u' a')]
theorem twoRecipArcs_const (g : ℕ) (c u a u' a' : R) (i : Fin 4) :
    MvPowerSeries.constantCoeff (twoRecipArcs g c u a u' a' i) =
      (![u,a,u',a'] : Fin 4 → R) i := by
  fin_cases i <;> simp [twoRecipArcs,leftAffineLift_const,rightAffineLift_const,
    recipArcU_constant,recipArcV_constant]
theorem twoRecipArcs_curve (g : ℕ) (c u a u' a' : R)
    (h : a^2=u*recipH g c u) (h' : a'^2=u'*recipH g c u') :
    let v := twoRecipArcs g c u a u' a'
    (v 1)^2=v 0*(1+MvPowerSeries.C c*(v 0)^(2*g+1)) ∧
      (v 3)^2=v 2*(1+MvPowerSeries.C c*(v 2)^(2*g+1)) := by
  constructor
  · change (leftAffineLift (recipArcV g c u a))^2 =
      leftAffineLift (recipArcU g c u)*(1+MvPowerSeries.C c*(leftAffineLift (recipArcU g c u))^(2*g+1))
    simpa only [map_pow,map_mul,map_add,map_one,leftAffineLift_C] using
      congrArg (leftAffineLift (R:=R)) (recipArc_curve g c u a h)
  · change (rightAffineLift (recipArcV g c u' a'))^2 =
      rightAffineLift (recipArcU g c u')*(1+MvPowerSeries.C c*(rightAffineLift (recipArcU g c u'))^(2*g+1))
    simpa only [map_pow,map_mul,map_add,map_one,rightAffineLift_C] using
      congrArg (rightAffineLift (R:=R)) (recipArc_curve g c u' a' h')
theorem twoRecipArcs_matches (f : R →+* K) (g : ℕ) (c u a u' a' : R)
    (x y z t : K) (hx : f u*x=1) (hz : f u'*z=1)
    (hy : y^2=x^(2*g+1)+f c) (ht : t^2=z^(2*g+1)+f c)
    (hyn : y≠0) (htn : t≠0)
    (h : a^2=u*recipH g c u) (h' : a'^2=u'*recipH g c u')
    (ha : f a=y*(f u)^(g+1)) (ha' : f a'=t*(f u')^(g+1)) :
    let v := twoRecipArcs g c u a u' a'
    let M := MvPowerSeries.map (σ:=Fin 2) f
    let q := scaledNestedAffine (2*g+1) ((f a)^(4*g)) ((f a')^(4*g)) (![x,y,z,t] : Fin 4 → K)
    let b := fun i => flattenTwo (q i)
    M (v 0)*b 0=1 ∧ M (v 2)*b 2=1 ∧
      b 1=M (v 1)*(b 0)^(g+1) ∧ b 3=M (v 3)*(b 2)^(g+1) := by
  intro v M q b
  have hleft := reciprocal_arc_matches f g c u a x y hx hy hyn h ha
  have hright := reciprocal_arc_matches f g c u' a' z t hz ht htn h' ha'
  let L := leftAffineLift (R:=K)
  let R' := rightAffineLift (R:=K)
  have e0 : M (v 0)=L ((recipArcU g c u).map f) := leftAffineLift_map f _
  have e1 : M (v 1)=L ((recipArcV g c u a).map f) := leftAffineLift_map f _
  have e2 : M (v 2)=R' ((recipArcU g c u').map f) := rightAffineLift_map f _
  have e3 : M (v 3)=R' ((recipArcV g c u' a').map f) := rightAffineLift_map f _
  have d0 : b 0=L (PowerSeries.rescale ((f a)^(4*g)) (jetX x y)) := rfl
  have d1 : b 1=L (PowerSeries.rescale ((f a)^(4*g)) (jetY (2*g+1) x y)) := rfl
  have d2 : b 2=R' (PowerSeries.rescale ((f a')^(4*g)) (jetX z t)) := rfl
  have d3 : b 3=R' (PowerSeries.rescale ((f a')^(4*g)) (jetY (2*g+1) z t)) := rfl
  have hu1 : M (v 0)*b 0=1 := by
    rw [e0,d0,←map_mul]
    rw [hleft.1,map_one]
  have hu2 : M (v 2)*b 2=1 := by
    rw [e2,d2,←map_mul]
    rw [hright.1,map_one]
  have hv1 : M (v 1)=b 1*(M (v 0))^(g+1) := by
    rw [e1,e0,d1]
    simpa only [map_mul,map_pow] using congrArg L hleft.2
  have hv2 : M (v 3)=b 3*(M (v 2))^(g+1) := by
    rw [e3,e2,d3]
    simpa only [map_mul,map_pow] using congrArg R' hright.2
  refine ⟨hu1,hu2,?_,?_⟩
  · rw [hv1,mul_assoc,←mul_pow,hu1,one_pow,mul_one]
  · rw [hv2,mul_assoc,←mul_pow,hu2,one_pow,mul_one]
end DotFaltIntegralJet
end

-- FaltReciprocalNormalizedEval
section
namespace DotFaltIntegralJet
open DotFaltGraphSaturation DotFaltActualInfinityJet DotFaltAuxiliarySection
open DotFaltActualTensorJet DotFaltActualAntidiagonal
variable {R : Type*} [CommRing R]
theorem normalizedRecip_eq_evalFour {g A B : ℕ} (v : NumeratorColumn g A B → ℤ)
    (c u a u' a' x z : R) (hx : u*x=1) (hz : u'*z=1)
    (h : a^2=u*(1+c*u^(2*g+1))) (h' : a'^2=u'*(1+c*u'^(2*g+1))) :
    normalizedRecipNumerator g A B c u a u' a' (freeColumnNumerator v) =
      (a^A*a'^B)*evalFour (![x,a*x^(g+1),z,a'*z^(g+1)] : Fin 4 → R) (freeColumnNumerator v) := by
  let P := freeColumnNumerator v
  obtain ⟨hA,hB⟩ := freeColumnNumerator_support v
  have hAA (j) (hj : j ∈ P.support) : 2*j 0+(2*g+1)*j 1 ≤ A := by
    have h₀ := hA j hj
    rw [exponentWeight,Fin.sum_univ_four] at h₀
    change 2*j 0+(2*g+1)*j 1+0*j 2+0*j 3 ≤ A at h₀
    simpa only [zero_mul,add_zero] using h₀
  have hBB (j) (hj : j ∈ P.support) : 2*j 2+(2*g+1)*j 3 ≤ B := by
    have h₀ := hB j hj
    rw [exponentWeight,Fin.sum_univ_four] at h₀
    change 0*j 0+0*j 1+2*j 2+(2*g+1)*j 3 ≤ B at h₀
    simpa only [zero_mul,zero_add] using h₀
  rw [evalFour_support]
  exact bothInfinityNumerator_eq_affine g A B c u x a u' z a' hx hz h h' _ _ _ _ _ _ hAA hBB
end DotFaltIntegralJet
end
