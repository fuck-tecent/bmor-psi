import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk019

-- FaltFormalCurveGraphRothJet
section
namespace DotFaltActualTensorJet
open DotFaltIntegralJet DotFaltActualAntidiagonal DotFaltAffineCatalan DotFaltOverlap
open DotFaltAuxiliarySection
open scoped TensorProduct
variable {S : Type*} [CommRing S] [Algebra ℚ S]
noncomputable def curveEval (g : ℕ) (c : ℚ) (a b : S)
    (h : b^2=a^(2*g+1)+algebraMap ℚ S c) : Chart g c →ₐ[ℚ] S where
  toRingHom := mapChart (equation (2*g+1) c) (algebraMap ℚ S) a b (by
    simpa [equation,Polynomial.eval₂_add,Polynomial.eval₂_pow] using h)
  commutes' r := by apply mapChart_k
theorem curveEval_x (g : ℕ) (c : ℚ) (a b : S) (h : b^2=a^(2*g+1)+algebraMap ℚ S c) :
    curveEval g c a b h (x (equation (2*g+1) c)) = a := by
  exact mapChart_x _ _ _ _ (by simpa [equation,Polynomial.eval₂_add,Polynomial.eval₂_pow] using h)
theorem curveEval_y (g : ℕ) (c : ℚ) (a b : S) (h : b^2=a^(2*g+1)+algebraMap ℚ S c) :
    curveEval g c a b h (y (equation (2*g+1) c)) = b := by
  exact mapChart_y _ _ _ _ (by simpa [equation,Polynomial.eval₂_add,Polynomial.eval₂_pow] using h)
theorem pair_eval_left (g : ℕ) (c : ℚ) (l r : Chart g c →ₐ[ℚ] S) (s : Chart g c) :
    liftQ l r (affinePairLeft g c s) = l s := by
  change liftQ l r (s ⊗ₜ[ℚ] (1 : Chart g c)) = _
  exact (liftQ_tmul l r s 1).trans (by rw [map_one,mul_one])
theorem pair_eval_right (g : ℕ) (c : ℚ) (l r : Chart g c →ₐ[ℚ] S) (s : Chart g c) :
    liftQ l r (affinePairRight g c s) = r s := by
  change liftQ l r ((1 : Chart g c) ⊗ₜ[ℚ] s) = _
  exact (liftQ_tmul l r 1 s).trans (by rw [map_one,one_mul])
theorem formal_graph_mixed_vanish
    {R : Type*} [CommRing R] (e : R →+* S) (he : Function.Injective e)
    {g A B : ℕ} (c : ℚ) (w : NumeratorColumn g A B → ℤ) (m i j : ℕ)
    (hN : affineColumnNumerator c w ∈ (affineAntidiagonalIdeal g c)^m)
    (z : Fin 4 → PowerSeries R)
    (hL : (PowerSeries.map e (z 1))^2 =
      (PowerSeries.map e (z 0))^(2*g+1)+algebraMap ℚ (PowerSeries S) c)
    (hR : (PowerSeries.map e (z 3))^2 =
      (PowerSeries.map e (z 2))^(2*g+1)+algebraMap ℚ (PowerSeries S) c)
    (hx : (z 2).constantCoeff=(z 0).constantCoeff)
    (hy : (z 3).constantCoeff+(z 1).constantCoeff=0)
    (k₀ : ℕ) (hk : k₀ < m-(i+j)) :
    (evalFour z (freeMixed (2*g+1) i j (freeColumnNumerator w))).coeff k₀ = 0 := by
  let ez : Fin 4 → PowerSeries S := fun k => PowerSeries.map e (z k)
  let L := curveEval g c (ez 0) (ez 1) hL
  let R' := curveEval g c (ez 2) (ez 3) hR
  let E := (liftQ L R').toRingHom
  let P := freeMixed (2*g+1) i j (freeColumnNumerator w)
  have hcoords (n : Fin 4) : E (actualVariables g c n) = ez n := by
    fin_cases n <;> simp [E,L,R',actualVariables,pair_eval_left,pair_eval_right,curveEval_x,curveEval_y]
  have hcomp : E (evalFour (actualVariables g c) P) = PowerSeries.map e (evalFour z P) := by
    have h1 := DFunLike.congr_fun (evalFour_comp E (actualVariables g c)) P
    have h2 := DFunLike.congr_fun (evalFour_comp (PowerSeries.map e) z) P
    have hh : (fun n => E (actualVariables g c n)) = ez := funext hcoords
    change _ = evalFour (fun n => E (actualVariables g c n)) P at h1
    change PowerSeries.map e (evalFour z P) = evalFour ez P at h2
    rw [hh] at h1
    exact h1.trans h2.symm
  have hJ : evalFour (actualVariables g c) P ∈ (affineAntidiagonalIdeal g c)^(m-(i+j)) := by
    dsimp only [P]
    rw [eval_freeColumnMixed]
    exact actual_mixed_antidiagonal_order g m i j c hN
  have hcmap (s : PowerSeries R) : (PowerSeries.map e s).constantCoeff = e s.constantCoeff := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff]
  let f := affine g c
  have hx' : (PowerSeries.X : PowerSeries S) ∣
      E (affinePairRight g c (x f))-E (affinePairLeft g c (x f)) := by
    have ha := hcoords 2
    have hb := hcoords 0
    change E (affinePairRight g c (x f)) = ez 2 at ha
    change E (affinePairLeft g c (x f)) = ez 0 at hb
    rw [ha,hb,PowerSeries.X_dvd_iff]
    simp [ez,hcmap,hx]
  have hy' : (PowerSeries.X : PowerSeries S) ∣
      E (affinePairRight g c (y f))+E (affinePairLeft g c (y f)) := by
    have ha := hcoords 3
    have hb := hcoords 1
    change E (affinePairRight g c (y f)) = ez 3 at ha
    change E (affinePairLeft g c (y f)) = ez 1 at hb
    rw [ha,hb,PowerSeries.X_dvd_iff]
    simp only [ez]
    rw [map_add,hcmap,hcmap,←map_add,hy,map_zero]
  have hd := DotFaltPrimitiveGamma.ideal_power_specialization E _ _ _ _
    (evalFour (actualVariables g c) P) PowerSeries.X (m-(i+j)) hJ hx' hy'
  rw [hcomp] at hd
  have hz := (PowerSeries.X_pow_dvd_iff.mp hd) k₀ hk
  apply he
  simpa only [PowerSeries.coeff_map,map_zero] using hz
end DotFaltActualTensorJet
end

-- FaltReflectedScaledArcMixedOrder
section
namespace DotFaltActualTensorJet
open DotFaltActualInfinityJet DotFaltIntegralJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {F : Type*} [Field F] [CharZero F]
noncomputable def reflectedScaledArc (g : ℕ) (x y : F) : Fin 4 → PowerSeries F :=
  ![PowerSeries.C x, PowerSeries.C y, scaledAffineX x y,
    scaledAffineY (2*g+1) x y]
theorem reflected_scaled_arc_mixed_order
    {g A B : ℕ} (c : ℚ) (w : NumeratorColumn g A B → ℤ) (m i j : ℕ)
    (hN : affineColumnNumerator c w ∈ (affineAntidiagonalIdeal g c)^m)
    (x y : F) (hxy : y^2 = x^(2*g+1)+algebraMap ℚ F c) :
    (PowerSeries.X : PowerSeries F)^(m-(i+j)) ∣
      evalFour (reflectedScaledArc g x y)
        (freeMixed (2*g+1) i j (freeColumnNumerator w)) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  let z := reflectedScaledArc g x y
  have hcoeff : algebraMap ℚ (PowerSeries F) c = PowerSeries.C (algebraMap ℚ F c) := by
    change algebraMap ℚ (PowerSeries F) c = algebraMap F (PowerSeries F) (algebraMap ℚ F c)
    exact IsScalarTower.algebraMap_apply ℚ F (PowerSeries F) c
  have hmap (a : PowerSeries F) : PowerSeries.map (RingHom.id F) a = a := by simp
  have hL : (PowerSeries.map (RingHom.id F) (z 1))^2 =
      (PowerSeries.map (RingHom.id F) (z 0))^(2*g+1)+algebraMap ℚ (PowerSeries F) c := by
    rw [hmap,hmap,hcoeff]
    change (PowerSeries.C y)^2 =
      (PowerSeries.C x)^(2*g+1)+PowerSeries.C (algebraMap ℚ F c)
    rw [← map_pow,hxy,map_add,map_pow]
  have hR : (PowerSeries.map (RingHom.id F) (z 3))^2 =
      (PowerSeries.map (RingHom.id F) (z 2))^(2*g+1)+algebraMap ℚ (PowerSeries F) c := by
    rw [hmap,hmap,hcoeff]
    exact scaledAffineY_curve (2*g+1) (algebraMap ℚ F c) x y hxy
  have hx : (z 2).constantCoeff = (z 0).constantCoeff := by
    change (scaledAffineX x y).constantCoeff = (PowerSeries.C x).constantCoeff
    simp [scaledAffineX]
  have hy : (z 3).constantCoeff+(z 1).constantCoeff = 0 := by
    change (scaledAffineY (2*g+1) x y).constantCoeff+(PowerSeries.C y).constantCoeff = 0
    rw [scaledAffineY_constant, PowerSeries.constantCoeff_C, neg_add_cancel]
  exact formal_graph_mixed_vanish (RingHom.id F) (fun _ _ h => h)
    c w m i j hN z hL hR hx hy n hn
end DotFaltActualTensorJet
end

-- FaltReflectedScaledArcSupportOrder
section
namespace DotFaltActualTensorJet
open DotFaltActualInfinityJet DotFaltIntegralJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {F : Type*} [Field F] [CharZero F]
theorem reflected_scaled_arc_support_order
    {g A B : ℕ} (c : ℚ) (w : NumeratorColumn g A B → ℤ) (m i j : ℕ)
    (hN : affineColumnNumerator c w ∈ (affineAntidiagonalIdeal g c)^m)
    (x y : F) (hxy : y^2 = x^(2*g+1)+algebraMap ℚ F c) :
    let P := freeMixed (2*g+1) i j (freeColumnNumerator w)
    (PowerSeries.X : PowerSeries F)^(m-(i+j)) ∣
      ∑ a ∈ P.support, PowerSeries.C (P.coeff a : F) *
        (PowerSeries.C x)^(a 0) * (PowerSeries.C y)^(a 1) *
        (scaledAffineX x y)^(a 2) * (scaledAffineY (2*g+1) x y)^(a 3) := by
  have h := reflected_scaled_arc_mixed_order c w m i j hN x y hxy
  rw [evalFour_support] at h
  simpa [reflectedScaledArc] using h
end DotFaltActualTensorJet
end

-- FaltActualBothInfinityIdeal
section
namespace DotFaltActualAntidiagonal
open Polynomial DotFaltAuxiliarySection DotFaltActualInfinityJet
open scoped BigOperators
variable {S R : Type*} [CommRing S] [CommRing R]
def bothInfinityNumerator {I : Type*} (g A B : ℕ) (u₁ v₁ u₂ v₂ c : R)
    (T : Finset I) (α : I → R) (i j r s : I → ℕ) : R :=
  ∑ a ∈ T, α a *
    v₁^(A-(2*i a+(2*g+1)*j a)) * (1+c*u₁^(2*g+1))^(i a+(g+1)*j a) *
    v₂^(B-(2*r a+(2*g+1)*s a)) * (1+c*u₂^(2*g+1))^(r a+(g+1)*s a)
private theorem both_infinity_curve_trunc (d m : ℕ) (c v : S) (U : PowerSeries S)
    (hU : U*(1+PowerSeries.C c*U^(d-1)) = (PowerSeries.C (-v)+PowerSeries.X)^2) :
    (X:S[X])^m ∣
      (PowerSeries.trunc m U)*(1+C c*(PowerSeries.trunc m U)^(d-1))-(C (-v)+X)^2 := by
  let H := Ideal.Quotient.mk (coefficientTail S m)
  let T := PowerSeries.trunc m U
  have htr : H (T : PowerSeries S) = H U := series_trunc_quot m U
  apply poly_dvd_of_zero_tail
  change H (((T*(1+C c*T^(d-1))-(C (-v)+X)^2 : S[X]) : PowerSeries S)) = 0
  rw [Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_one,
    Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_pow,
    Polynomial.coe_add,Polynomial.coe_C,Polynomial.coe_X]
  rw [map_sub,map_mul,map_add,map_one,map_mul,map_pow,htr,
    ←map_pow,←map_mul,←map_one H,←map_add,←map_mul,hU,sub_self]
private theorem both_infinity_numerator_trunc {I : Type*}
    (g A B m : ℕ) (u v c : S) (U : PowerSeries S)
    (T : Finset I) (α : I → S) (i j r s : I → ℕ)
    (hN : PowerSeries.X^m ∣ bothInfinityNumerator g A B
      (PowerSeries.C u) (PowerSeries.C v) U (PowerSeries.C (-v)+PowerSeries.X)
      (PowerSeries.C c) T (PowerSeries.C ∘ α) i j r s) :
    (X:S[X])^m ∣ bothInfinityNumerator g A B (C u) (C v)
      (PowerSeries.trunc m U) (C (-v)+X) (C c) T (C ∘ α) i j r s := by
  let H := Ideal.Quotient.mk (coefficientTail S m)
  let E := H.comp (Polynomial.coeToPowerSeries.ringHom : S[X] →+* PowerSeries S)
  have htr : H ((PowerSeries.trunc m U : S[X]) : PowerSeries S) = H U :=
    series_trunc_quot m U
  have hv : H (bothInfinityNumerator g A B
      (PowerSeries.C u) (PowerSeries.C v) U (PowerSeries.C (-v)+PowerSeries.X)
      (PowerSeries.C c) T (PowerSeries.C ∘ α) i j r s) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hN)
  apply poly_dvd_of_zero_tail
  change E _ = 0
  rw [←hv]
  unfold bothInfinityNumerator
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [E,map_mul,map_pow,map_add,map_one,RingHom.comp_apply,
    Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C,Polynomial.coe_X,htr,
    Function.comp_apply]
theorem both_infinity_mem_antidiagonal_power
    (f : S →+* R) (I : Ideal R) (g A B m : ℕ) (c u₁ v₁ : S)
    (U : PowerSeries S) (hU₀ : U.constantCoeff = u₁)
    (hU : U*(1+PowerSeries.C c*U^(2*g+1)) = (PowerSeries.C (-v₁)+PowerSeries.X)^2)
    (u₂ v₂ : R) (huI : u₂-f u₁ ∈ I) (hvI : v₂+f v₁ ∈ I)
    (hcurve : v₂^2=u₂*(1+f c*u₂^(2*g+1)))
    (hJ : IsUnit (1+f c*((2*g+2:ℕ):R)*(f u₁)^(2*g+1)))
    {ι : Type*} (T : Finset ι) (α : ι → S) (i j r s : ι → ℕ)
    (hN : PowerSeries.X^m ∣ bothInfinityNumerator g A B
      (PowerSeries.C u₁) (PowerSeries.C v₁) U (PowerSeries.C (-v₁)+PowerSeries.X)
      (PowerSeries.C c) T (PowerSeries.C ∘ α) i j r s) :
    bothInfinityNumerator g A B (f u₁) (f v₁) u₂ v₂ (f c) T (f ∘ α) i j r s ∈ I^m := by
  by_cases hm : m=0
  · subst m
    simp
  let d := 2*g+2
  let δ := v₂+f v₁
  let X₀ := (PowerSeries.trunc m U).eval₂ f δ
  let Q := Ideal.Quotient.mk (I^m)
  let Q₁ := Ideal.Quotient.mk I
  have hX₀ : Q₁ X₀ = Q₁ (f u₁) := by
    change Q₁ ((PowerSeries.trunc m U).eval₂ f δ) = _
    rw [eval₂_residue_zero f I δ hvI,←coeff_zero_eq_eval_zero,
      PowerSeries.coeff_trunc,if_pos (Nat.pos_of_ne_zero hm),
      PowerSeries.coeff_zero_eq_constantCoeff,hU₀]
  have hX₂ : Q₁ u₂ = Q₁ (f u₁) := (Ideal.Quotient.eq).mpr huI
  let J := 1+f c*secantSum d X₀ u₂
  have hsec : J-(1+f c*(d:R)*(f u₁)^(d-1)) ∈ I := by
    apply (Ideal.Quotient.eq).mp
    have he : Q₁ (secantSum d X₀ u₂) = (d:(R ⧸ I))*(Q₁ (f u₁))^(d-1) := by
      simp only [secantSum,map_sum,map_mul,map_pow,hX₀,hX₂]
      exact secant_self_again d (Q₁ (f u₁))
    change Q₁ (1+f c*secantSum d X₀ u₂) =
      Q₁ (1+f c*(d:R)*(f u₁)^(d-1))
    simp only [map_add,map_one,map_mul,map_pow,map_natCast,he] <;> ring
  have hJ' : IsUnit (Q J) := by
    apply unit_mod_ideal_power I m _ _ _ hsec
    simpa only [d,show 2*g+2-1=2*g+1 by omega] using hJ
  have hv₂ : f (-v₁)+δ=v₂ := by dsimp [δ]; rw [map_neg]; abel
  have hcurve₀ : X₀*(1+f c*X₀^(d-1))-v₂^2 ∈ I^m := by
    have hh : U*(1+PowerSeries.C c*U^(d-1)) =
        (PowerSeries.C (-v₁)+PowerSeries.X)^2 := by
      simpa only [d,show 2*g+2-1=2*g+1 by omega] using hU
    have h := eval₂_dvd_mem_power f I hvI m (both_infinity_curve_trunc d m c v₁ U hh)
    simpa only [eval₂_sub,eval₂_pow,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,eval₂_one,X₀,δ,hv₂] using h
  have hdiff : Q X₀ = Q u₂ := by
    have hv : X₀*(1+f c*X₀^(d-1))-v₂^2 = J*(X₀-u₂) := by
      have hE := (explicit_infinity_divided_differences g (f c) X₀ u₂).1
      rw [hcurve]
      have hd : d-1=2*g+1 := by dsimp [d] <;> omega
      rw [hd]
      change _ = (1+f c*secantSum (2*g+2) X₀ u₂)*(X₀-u₂)
      exact hE.trans (mul_comm _ _)
    rw [hv] at hcurve₀
    have hzero : Q J * (Q X₀-Q u₂) = 0 := by
      rw [←map_sub,←map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hcurve₀
    obtain ⟨e,he⟩ := hJ'
    rw [←he] at hzero
    have hh := congrArg (fun a : R ⧸ I^m => (↑(e⁻¹) : R ⧸ I^m)*a) hzero
    have hh' : (↑(e⁻¹) : R ⧸ I^m)*(e : R ⧸ I^m)=1 := by simp
    rw [←mul_assoc,hh',one_mul,mul_zero] at hh
    exact sub_eq_zero.mp hh
  have he := eval₂_dvd_mem_power f I hvI m (both_infinity_numerator_trunc g A B m
    u₁ v₁ c U T α i j r s hN)
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr he
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Q _ = 0
  rw [←hz]
  unfold bothInfinityNumerator
  rw [eval₂_finsetSum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hx : Ideal.Quotient.mk (I^m) ((PowerSeries.trunc m U).eval₂ f (v₂+f v₁)) =
      Ideal.Quotient.mk (I^m) u₂ := hdiff
  have hv' : Ideal.Quotient.mk (I^m) (f (-v₁)) +
      (Ideal.Quotient.mk (I^m) v₂ + Ideal.Quotient.mk (I^m) (f v₁)) =
      Ideal.Quotient.mk (I^m) v₂ := by
    rw [map_neg,map_neg]
    abel
  simp only [eval₂_mul,eval₂_pow,eval₂_add,eval₂_C,eval₂_X,eval₂_one,map_mul,map_pow,
    map_add,map_one,Function.comp_apply,Q,δ,hx,hv']
end DotFaltActualAntidiagonal
end

-- FaltActualBothInfinitySeries
section
namespace DotFaltActualAntidiagonal
open Polynomial DotFaltAuxiliarySection DotFaltActualInfinityJet
open scoped BigOperators
variable {S F : Type*} [CommRing S] [Field F] [CharZero F]
theorem both_infinity_series_vanish
    (f : S →+* F) (hf : Function.Injective f) (g A B m : ℕ)
    (u v c : S) (y : F) (hu : f u ≠ 0) (hy : y ≠ 0)
    (hyv : f v = y*(f u)^(g+1))
    (hc : y^2=((f u)⁻¹)^(2*g+1)+f c)
    (hcurve : v^2=u*(1+c*u^(2*g+1)))
    (U : PowerSeries S) (hU : U.constantCoeff = u)
    (hV : (PowerSeries.C (-v)+PowerSeries.X)^2 =
      U*(1+PowerSeries.C c*U^(2*g+1)))
    {ι : Type*} (T : Finset ι) (α : ι → S) (i j r s : ι → ℕ)
    (hA : ∀ a ∈ T, 2*i a+(2*g+1)*j a ≤ A)
    (hB : ∀ a ∈ T, 2*r a+(2*g+1)*s a ≤ B)
    (hvan : PowerSeries.X^m ∣
      (∑ a ∈ T, PowerSeries.C (f (α a)) *
        (PowerSeries.C (f u)⁻¹)^(i a) * (PowerSeries.C y)^(j a) *
        (scaledAffineX (f u)⁻¹ y)^(r a) * (scaledAffineY (2*g+1) (f u)⁻¹ y)^(s a) :
        PowerSeries F)) :
    PowerSeries.X^m ∣ bothInfinityNumerator g A B
      (PowerSeries.C u) (PowerSeries.C v) U (PowerSeries.C (-v)+PowerSeries.X)
      (PowerSeries.C c) T (PowerSeries.C ∘ α) i j r s := by
  let U' := PowerSeries.map f U
  let V' := PowerSeries.C (-f v)+PowerSeries.X
  let W' := 1+PowerSeries.C (f c)*U'^(2*g+1)
  let τ := PowerSeries.C ((4*y^2)⁻¹)*(U'⁻¹-PowerSeries.C (f u)⁻¹)
  have hU' : U'.constantCoeff = f u := by
    change (PowerSeries.map f U).constantCoeff = f u
    rw [←PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff,hU]
  have hV' : (V')^2 = U'*W' := by
    have h := congrArg (PowerSeries.map f) hV
    simpa only [map_add,map_one,map_mul,map_pow,PowerSeries.map_C,
      PowerSeries.map_X,map_neg,U',V',W'] using h
  have hτ0 : τ.constantCoeff = 0 := by
    change (PowerSeries.C ((4*y^2)⁻¹)*(U'⁻¹-PowerSeries.C (f u)⁻¹)).constantCoeff = 0
    simp only [map_mul,map_sub,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_inv,
      hU',sub_self,mul_zero]
  have hτ : PowerSeries.X ∣ τ := by
    suffices PowerSeries.X^1 ∣ τ by simpa using this
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro n hn
    rw [show n=0 by omega,PowerSeries.coeff_zero_eq_constantCoeff,hτ0]
  let hs := PowerSeries.HasSubst.of_constantCoeff_zero hτ0
  let P := ∑ a ∈ T, PowerSeries.C (f (α a)) *
        (PowerSeries.C (f u)⁻¹)^(i a) * (PowerSeries.C y)^(j a) *
        (scaledAffineX (f u)⁻¹ y)^(r a) * (scaledAffineY (2*g+1) (f u)⁻¹ y)^(s a)
  have hP : PowerSeries.X^m ∣ P.subst τ := by
    obtain ⟨Z,hZ⟩ := hvan
    change P = PowerSeries.X^m*Z at hZ
    rw [hZ,PowerSeries.subst_mul hs,PowerSeries.subst_pow hs,PowerSeries.subst_X hs]
    exact (pow_dvd_pow_of_dvd hτ m).trans (dvd_mul_right _ _)
  have hN := reciprocal_weighted_numerator T g A B (f c) (f u) (f v) y
    hu hy hyv hc U' hU' hV' (f ∘ α) i j r s hB
  change normalizedNumerator T B (fun t => (f v)^A * f (α t)*((f u)⁻¹)^(i t)*y^(j t))
    r s g V' W' = (PowerSeries.C ((f v)^A)*V'^B)*P.subst τ at hN
  have hydiv : f v / (f u)^(g+1) = y :=
    (div_eq_iff (pow_ne_zero _ hu)).mpr hyv
  have hcurveF : (f v)^2 = f u*(1+f c*(f u)^(2*g+1)) := by
    simpa only [map_add,map_one,map_mul,map_pow] using congrArg f hcurve
  have hleft (a : ι) (ha : a ∈ T) :
      (f v)^A*((f u)⁻¹)^(i a)*y^(j a) =
      (f v)^(A-(2*i a+(2*g+1)*j a))*(1+f c*(f u)^(2*g+1))^(i a+(g+1)*j a) := by
    rw [←hydiv]
    exact infinity_weighted_monomial g _ _ A _ _ _ hu hcurveF (hA a ha)
  have hmatch :
      PowerSeries.map f (bothInfinityNumerator g A B
        (PowerSeries.C u) (PowerSeries.C v) U (PowerSeries.C (-v)+PowerSeries.X)
        (PowerSeries.C c) T (PowerSeries.C ∘ α) i j r s) =
      normalizedNumerator T B (fun t => (f v)^A * f (α t)*((f u)⁻¹)^(i t)*y^(j t))
        r s g V' W' := by
    rw [bothInfinityNumerator,normalizedNumerator,map_sum]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [Function.comp_apply,map_mul,map_pow,map_add,map_one,PowerSeries.map_C,
      PowerSeries.map_X,map_neg,V',W',U']
    have h := congrArg (PowerSeries.C : F →+* PowerSeries F) (hleft a ha)
    simp only [map_mul,map_pow,map_add,map_one] at h
    have hbase : (PowerSeries.X : PowerSeries F)+(-(PowerSeries.C (f v))) =
        -(PowerSeries.C (f v))+PowerSeries.X := add_comm _ _
    calc
      _ = PowerSeries.C (f (α a)) *
          ((PowerSeries.C (f v))^A*(PowerSeries.C (f u)⁻¹)^(i a)*
            (PowerSeries.C y)^(j a)) *
          (PowerSeries.C (-f v)+PowerSeries.X)^(B-(2*r a+(2*g+1)*s a)) *
          (1+PowerSeries.C (f c)*((PowerSeries.map f U)^(2*g+1)))^(r a+(g+1)*s a) := by
            rw [h]
            simp only [map_neg,hbase] <;> ring
      _ = _ := by simp only [map_neg,hbase] <;> ring
  have hp : PowerSeries.X^m ∣
      PowerSeries.map f (bothInfinityNumerator g A B
        (PowerSeries.C u) (PowerSeries.C v) U (PowerSeries.C (-v)+PowerSeries.X)
        (PowerSeries.C c) T (PowerSeries.C ∘ α) i j r s) := by
    rw [hmatch,hN]
    exact dvd_mul_of_dvd_right hP _
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro n hn
  apply hf
  rw [←PowerSeries.coeff_map,map_zero]
  exact PowerSeries.X_pow_dvd_iff.mp hp n hn
end DotFaltActualAntidiagonal
end

-- FaltActualBothInfinityAway
section
namespace DotFaltActualAntidiagonal
open Polynomial DotFaltInfinityJet DotFaltActualInfinityJet
open scoped BigOperators
theorem both_infinity_actual_away
    {S R F : Type*} [CommRing S] [CommRing R] [Field F] [CharZero F]
    (f : S →+* R) (k : S →+* F) (hk : Function.Injective k)
    (I : Ideal R) (g A B m : ℕ) (c u₁ v₁ : S) (y : F)
    (hu : k u₁ ≠ 0) (hy : y ≠ 0) (hyv : k v₁=y*(k u₁)^(g+1))
    (hfield : y^2=((k u₁)⁻¹)^(2*g+1)+k c)
    (h₁ : v₁^2=u₁*(1+c*u₁^(2*g+1)))
    (u₂ v₂ : R) (huI : u₂-f u₁ ∈ I) (hvI : v₂+f v₁ ∈ I)
    (h₂ : v₂^2=u₂*(1+f c*u₂^(2*g+1)))
    (hJ : IsUnit (1+f c*((2*g+2:ℕ):R)*(f u₁)^(2*g+1)))
    (hJ' : 1+k c*((2*g+2:ℕ):F)*(k u₁)^(2*g+1) ≠ 0)
    {ι : Type*} (T : Finset ι) (α : ι → S) (i j r s : ι → ℕ)
    (hA : ∀ a ∈ T, 2*i a+(2*g+1)*j a ≤ A)
    (hB : ∀ a ∈ T, 2*r a+(2*g+1)*s a ≤ B)
    (hvan : PowerSeries.X^m ∣
      (∑ a ∈ T, PowerSeries.C (k (α a)) *
        (PowerSeries.C (k u₁)⁻¹)^(i a) * (PowerSeries.C y)^(j a) *
        (scaledAffineX (k u₁)⁻¹ y)^(r a) * (scaledAffineY (2*g+1) (k u₁)⁻¹ y)^(s a) :
        PowerSeries F)) :
    bothInfinityNumerator g A B (f u₁) (f v₁) u₂ v₂ (f c) T (f ∘ α) i j r s ∈ I^m := by
  let G : S[X] := X*(1+C c*X^(2*g+1))
  let J := 1+c*((2*g+2:ℕ):S)*u₁^(2*g+1)
  have hG : G.derivative.eval u₁ = J := by
    have h : G = X+C c*X^(2*g+2) := by dsimp [G]; rw [pow_succ]; ring
    rw [h]
    simp only [J,derivative_add,derivative_X,derivative_mul,derivative_C,zero_mul,zero_add,
      derivative_X_pow,eval_add,eval_one,eval_mul,eval_C,eval_natCast,eval_pow,eval_X]
    rw [show 2*g+2-1=2*g+1 by omega, mul_assoc]
  let L := Localization.Away J
  let l := algebraMap S L
  haveI : IsLocalization.Away (G.derivative.eval u₁) L := by rw [hG]; infer_instance
  have hc : G.eval u₁ = (-v₁)^2 := by
    simpa only [G,eval_mul,eval_add,eval_pow,eval_one,eval_C,eval_X,neg_sq] using h₁.symm
  obtain ⟨U,hU,hV,_⟩ := implicit_chart_series_away G u₁ (-v₁) hc L
  have hV' : (PowerSeries.C (-l v₁)+PowerSeries.X)^2 =
      U*(1+PowerSeries.C (l c)*U^(2*g+1)) := by
    have hconst (a : L) : (algebraMap L (PowerSeries L)) a = PowerSeries.C a := rfl
    simpa only [G,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,
      Polynomial.map_one,Polynomial.map_X,Polynomial.map_C,map_mul,map_add,map_pow,
      map_neg,map_one,Polynomial.aeval_C,Polynomial.aeval_X,hconst] using hV.symm
  let f' : L →+* R := IsLocalization.Away.lift J (g := f) (by
    simpa only [J,map_add,map_one,map_pow,map_mul,map_natCast] using hJ)
  let k' : L →+* F := IsLocalization.Away.lift J (g := k) (isUnit_iff_ne_zero.mpr (by
    simpa only [J,map_add,map_one,map_pow,map_mul,map_natCast] using hJ'))
  have ef (a : S) : f' (l a) = f a := IsLocalization.Away.lift_eq J _ _
  have ek (a : S) : k' (l a) = k a := IsLocalization.Away.lift_eq J _ _
  have hk' : Function.Injective k' := by
    apply (injective_iff_map_eq_zero k').mpr
    intro z hz
    obtain ⟨e,b,hb⟩ := IsLocalization.Away.surj J z
    have hh := congrArg k' hb
    simp only [map_mul,map_pow] at hh
    change k' z * (k' (l J))^e = k' (l b) at hh
    rw [hz,zero_mul,ek] at hh
    have hb0 : b = 0 := hk (hh.symm.trans (map_zero k).symm)
    rw [hb0,map_zero] at hb
    obtain ⟨a,ha⟩ := (IsLocalization.Away.algebraMap_isUnit (S := L) J).pow e
    rw [←ha] at hb
    calc
      z = (z*(a:L))*(↑(a⁻¹):L) := by simp [mul_assoc]
      _ = 0 := by rw [hb,zero_mul]
  have h₁' : (l v₁)^2 = l u₁*(1+l c*(l u₁)^(2*g+1)) := by
    simpa only [map_add,map_one,map_mul,map_pow] using congrArg l h₁
  have hn := both_infinity_series_vanish k' hk' g A B m (l u₁) (l v₁) (l c) y
      (by rwa [ek]) hy (by rwa [ek,ek]) (by rwa [ek,ek]) h₁' U hU hV'
      T (l ∘ α) i j r s hA hB (by simpa only [Function.comp_apply,ek] using hvan)
  have hh := both_infinity_mem_antidiagonal_power f' I g A B m (l c) (l u₁) (l v₁)
    U hU hV'.symm u₂ v₂ (by rwa [ef]) (by rwa [ef]) (by rwa [ef])
    (by rwa [ef,ef]) T (l ∘ α) i j r s hn
  have hcomp : f' ∘ (l ∘ α) = f ∘ α := by funext a; exact ef _
  simpa only [ef,hcomp] using hh
end DotFaltActualAntidiagonal
end

-- FaltActualMixedBothInfinity
section
namespace DotFaltActualTensorJet
open DotFaltIntegralJet DotFaltActualAntidiagonal DotFaltActualInfinityJet DotFaltAuxiliarySection
theorem actual_mixed_both_infinity_away
    {S R F : Type*} [CommRing S] [CommRing R] [Field F] [CharZero F]
    (f : S →+* R) (k : S →+* F) (hk : Function.Injective k)
    (I : Ideal R) {g A B : ℕ} (m i j : ℕ) (c : ℤ)
    (w : NumeratorColumn g A B → ℤ)
    (hN : affineColumnNumerator c w ∈ (affineAntidiagonalIdeal g c)^m)
    (u₁ v₁ : S) (y : F) (hu : k u₁ ≠ 0) (hy : y ≠ 0)
    (hyv : k v₁=y*(k u₁)^(g+1))
    (hfield : y^2=((k u₁)⁻¹)^(2*g+1)+k (c:S))
    (h₁ : v₁^2=u₁*(1+(c:S)*u₁^(2*g+1)))
    (u₂ v₂ : R) (huI : u₂-f u₁ ∈ I) (hvI : v₂+f v₁ ∈ I)
    (h₂ : v₂^2=u₂*(1+f (c:S)*u₂^(2*g+1)))
    (hJ : IsUnit (1+f (c:S)*((2*g+2:ℕ):R)*(f u₁)^(2*g+1)))
    (hJ' : 1+k (c:S)*((2*g+2:ℕ):F)*(k u₁)^(2*g+1) ≠ 0) :
    let P := freeMixed (2*g+1) i j (freeColumnNumerator w)
    bothInfinityNumerator g (A+2*(2*g)*i) (B+2*(2*g)*j)
      (f u₁) (f v₁) u₂ v₂ (f (c:S)) P.support
      (f ∘ fun a => (P.coeff a : S)) (fun a => a 0) (fun a => a 1)
      (fun a => a 2) (fun a => a 3) ∈ I^(m-(i+j)) := by
  intro P
  obtain ⟨hA, hB⟩ := freeColumnNumerator_support w
  obtain ⟨hLA,hRB⟩ := freeMixed_support (d := 2*g+1) (by omega) i j _ hA hB
  have hfield' : y^2=((k u₁)⁻¹)^(2*g+1)+algebraMap ℚ F (c : ℚ) := by
    simpa only [map_intCast] using hfield
  have hV := reflected_scaled_arc_support_order c w m i j hN (k u₁)⁻¹ y hfield'
  refine both_infinity_actual_away f k hk I g _ _ _ (c:S) u₁ v₁ y hu hy hyv
    hfield h₁ u₂ v₂ huI hvI h₂ hJ hJ' P.support (fun a => (P.coeff a : S))
    (fun a => a 0) (fun a => a 1) (fun a => a 2) (fun a => a 3) ?_ ?_ ?_
  · intro a ha
    have h := hLA a ha
    rw [exponentWeight,Fin.sum_univ_four] at h
    change 2*a 0+(2*g+1)*a 1+0*a 2+0*a 3 ≤ A+2*(2*g+1-1)*i at h
    simpa only [zero_mul,add_zero,Nat.add_sub_cancel] using h
  · intro a ha
    have h := hRB a ha
    rw [exponentWeight,Fin.sum_univ_four] at h
    change 0*a 0+0*a 1+2*a 2+(2*g+1)*a 3 ≤ B+2*(2*g+1-1)*j at h
    simpa only [zero_mul,zero_add,Nat.add_sub_cancel] using h
  · simpa only [map_intCast] using hV
end DotFaltActualTensorJet
end

-- FaltActualInfinityChartCoverage
section
namespace DotFaltActualAntidiagonal
open DotFaltAuxiliarySection DotFaltLocalInfinityRegular DotFaltActualInfinityJet
open scoped BigOperators
variable {R : Type*} [CommRing R]
theorem reciprocal_coordinate_coprime_derivative (g : ℕ) (c u : R) :
    IsCoprime u (1+c*((2*g+2:ℕ):R)*u^(2*g+1)) := by
  refine ⟨-(c*((2*g+2:ℕ):R)*u^(2*g)),1,?_⟩
  rw [pow_succ u (2*g)]
  ring
theorem reciprocal_derivative_isUnit_at_boundary [IsLocalRing R]
    (g : ℕ) (c u : R) (hu : u ∈ IsLocalRing.maximalIdeal R) :
    IsUnit (1+c*((2*g+2:ℕ):R)*u^(2*g+1)) := by
  let J := IsLocalRing.maximalIdeal R
  have hm : c*((2*g+2:ℕ):R)*u^(2*g+1) ∈ J :=
    J.mul_mem_left _ (J.pow_mem_of_mem hu _ (by omega))
  have hn : -(c*((2*g+2:ℕ):R)*u^(2*g+1)) ∈ nonunits R := J.neg_mem hm
  simpa only [sub_neg_eq_add] using
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hn
theorem bothInfinityNumerator_eq_mixed_left {I : Type*}
    (g A B : ℕ) (c u₁ ui₁ v₁ u₂ v₂ : R) (hu₁ : u₁*ui₁=1)
    (h₁ : v₁^2=u₁*(1+c*u₁^(2*g+1)))
    (T : Finset I) (α : I → R) (i j r s : I → ℕ)
    (hA : ∀ a ∈ T, 2*i a+(2*g+1)*j a ≤ A) :
    bothInfinityNumerator g A B u₁ v₁ u₂ v₂ c T α i j r s =
      v₁^A*mixedWeightedNumerator g B ui₁ (v₁*ui₁^(g+1)) v₂
        (1+c*u₂^(2*g+1)) T α i j r s := by
  rw [bothInfinityNumerator,mixedWeightedNumerator,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  let p := v₁^(A-(2*i a+(2*g+1)*j a))*(1+c*u₁^(2*g+1))^(i a+(g+1)*j a)
  let q := v₂^(B-(2*r a+(2*g+1)*s a))*(1+c*u₂^(2*g+1))^(r a+(g+1)*s a)
  have hp : p = v₁^A*ui₁^(i a)*(v₁*ui₁^(g+1))^(j a) :=
    (weighted_monomial_with_inverse g (i a) (j a) A _ _ _ _ hu₁ h₁ (hA a ha)).symm
  calc
    _ = α a*p*q := by dsimp only [p,q]; ac_rfl
    _ = _ := by rw [hp]; dsimp only [q]; ac_rfl
theorem bothInfinityNumerator_eq_affine {I : Type*}
    (g A B : ℕ) (c u₁ ui₁ v₁ u₂ ui₂ v₂ : R) (hu₁ : u₁*ui₁=1) (hu₂ : u₂*ui₂=1)
    (h₁ : v₁^2=u₁*(1+c*u₁^(2*g+1))) (h₂ : v₂^2=u₂*(1+c*u₂^(2*g+1)))
    (T : Finset I) (α : I → R) (i j r s : I → ℕ)
    (hA : ∀ a ∈ T, 2*i a+(2*g+1)*j a ≤ A)
    (hB : ∀ a ∈ T, 2*r a+(2*g+1)*s a ≤ B) :
    bothInfinityNumerator g A B u₁ v₁ u₂ v₂ c T α i j r s =
      (v₁^A*v₂^B)*(∑ a ∈ T, α a*ui₁^(i a)*(v₁*ui₁^(g+1))^(j a)*
        ui₂^(r a)*(v₂*ui₂^(g+1))^(s a)) := by
  rw [bothInfinityNumerator,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  let p := v₁^(A-(2*i a+(2*g+1)*j a))*(1+c*u₁^(2*g+1))^(i a+(g+1)*j a)
  let q := v₂^(B-(2*r a+(2*g+1)*s a))*(1+c*u₂^(2*g+1))^(r a+(g+1)*s a)
  have hp : p = v₁^A*ui₁^(i a)*(v₁*ui₁^(g+1))^(j a) :=
    (weighted_monomial_with_inverse g (i a) (j a) A _ _ _ _ hu₁ h₁ (hA a ha)).symm
  have hq : q = v₂^B*ui₂^(r a)*(v₂*ui₂^(g+1))^(s a) :=
    (weighted_monomial_with_inverse g (r a) (s a) B _ _ _ _ hu₂ h₂ (hB a ha)).symm
  calc
    _ = α a*p*q := by dsimp only [p,q]; ac_rfl
    _ = _ := by rw [hp,hq]; ac_rfl
theorem bothInfinityNumerator_swap {I : Type*}
    (g A B : ℕ) (c u₁ v₁ u₂ v₂ : R)
    (T : Finset I) (α : I → R) (i j r s : I → ℕ) :
    bothInfinityNumerator g A B u₁ v₁ u₂ v₂ c T α i j r s =
    bothInfinityNumerator g B A u₂ v₂ u₁ v₁ c T α r s i j := by
  unfold bothInfinityNumerator
  apply Finset.sum_congr rfl
  intro a _
  ac_rfl
theorem reciprocal_antidiagonal_eq_affine
    (g : ℕ) (u₁ ui₁ v₁ u₂ ui₂ v₂ : R) (h₁ : u₁*ui₁=1) (h₂ : u₂*ui₂=1) :
    Ideal.span ({u₂-u₁,v₂+v₁} : Set R) =
      Ideal.span ({ui₂-ui₁,v₂*ui₂^(g+1)+v₁*ui₁^(g+1)} : Set R) := by
  let I := Ideal.span ({u₂-u₁,v₂+v₁} : Set R)
  let J := Ideal.span ({ui₂-ui₁,v₂*ui₂^(g+1)+v₁*ui₁^(g+1)} : Set R)
  have hu : u₂-u₁ = -(u₁*u₂)*(ui₂-ui₁) := by linear_combination u₁*h₂-u₂*h₁
  have hi : ui₂-ui₁ = -(ui₁*ui₂)*(u₂-u₁) := by linear_combination ui₁*h₂-ui₂*h₁
  have hz (n : ℕ) (x y : R) (K : Ideal R) (h : x-y ∈ K) : x^n-y^n ∈ K := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_pow,map_pow,(Ideal.Quotient.eq.mpr h),sub_self]
  have hIu : u₂-u₁ ∈ I := Ideal.subset_span (by simp)
  have hIv : v₂+v₁ ∈ I := Ideal.subset_span (by simp)
  have hJu : ui₂-ui₁ ∈ J := Ideal.subset_span (by simp)
  have hJv : v₂*ui₂^(g+1)+v₁*ui₁^(g+1) ∈ J := Ideal.subset_span (by simp)
  have hIui : ui₂-ui₁ ∈ I := hi.symm ▸ I.mul_mem_left _ hIu
  have hJui : u₂-u₁ ∈ J := hu.symm ▸ J.mul_mem_left _ hJu
  have hIvy : v₂*ui₂^(g+1)+v₁*ui₁^(g+1) ∈ I := by
    have h := I.add_mem (I.mul_mem_left (ui₂^(g+1)) hIv)
      (I.mul_mem_left (-v₁) (hz (g+1) ui₂ ui₁ I hIui))
    convert h using 1 <;> ring
  have hJvy : v₂+v₁ ∈ J := by
    have h := J.add_mem (J.mul_mem_left (u₂^(g+1)) hJv)
      (J.mul_mem_left (-(v₁*ui₁^(g+1))) (hz (g+1) u₂ u₁ J hJui))
    have hpow₁ : u₁^(g+1)*ui₁^(g+1)=1 := by rw [←mul_pow,h₁,one_pow]
    have hpow₂ : u₂^(g+1)*ui₂^(g+1)=1 := by rw [←mul_pow,h₂,one_pow]
    have he : u₂^(g+1)*(v₂*ui₂^(g+1)+v₁*ui₁^(g+1)) +
        (-(v₁*ui₁^(g+1)))*(u₂^(g+1)-u₁^(g+1)) = v₂+v₁ := by
      linear_combination v₂*hpow₂+v₁*hpow₁
    exact he ▸ h
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact hJui
    · exact hJvy
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact hIui
    · exact hIvy
end DotFaltActualAntidiagonal
end

-- FaltPadicMixedBothInfinity
section
namespace DotFaltActualTensorJet
open scoped Padic
open DotFaltIntegralJet DotFaltActualAntidiagonal DotFaltActualInfinityJet DotFaltAuxiliarySection
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_dvd_of_norm_le (t z : ℤ_[p]) (h : ‖z‖ ≤ ‖t‖) : t ∣ z := by
  by_cases ht : t = 0
  · have hz : z = 0 := norm_eq_zero.mp (le_antisymm (by simpa [ht] using h) (norm_nonneg z))
    simp [hz]
  · have ht' : (t : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr ht
    let b : ℤ_[p] := ⟨(z : ℚ_[p]) / (t : ℚ_[p]), by
      change ‖(z:ℚ_[p]) / (t:ℚ_[p])‖ ≤ 1
      rw [norm_div, PadicInt.norm_coe, PadicInt.norm_coe]
      exact (div_le_one (norm_pos_iff.mpr ht)).mpr h⟩
    refine ⟨b, Subtype.ext ?_⟩
    change (z:ℚ_[p]) = (t:ℚ_[p])*((z:ℚ_[p])/(t:ℚ_[p]))
    field_simp [ht']
theorem padic_norm_le_pow_of_mem (t J : ℤ_[p]) (n : ℕ)
    (h : J ∈ (Ideal.span {t})^n) : ‖J‖ ≤ ‖t‖^n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  obtain ⟨b,rfl⟩ := h
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg t) _) (PadicInt.norm_le_one b)
theorem padic_actual_mixed_both_infinity
    {g A B : ℕ} (m i j : ℕ) (c : ℤ) (w : NumeratorColumn g A B → ℤ)
    (hN : affineColumnNumerator c w ∈ (affineAntidiagonalIdeal g c)^m)
    (u v u' v' : ℤ_[p]) (y : ℚ_[p])
    (hu : u ≠ 0) (hy : y ≠ 0) (huSmall : ‖u‖ < 1)
    (hyv : (v:ℚ_[p])=y*(u:ℚ_[p])^(g+1))
    (hfield : y^2=((u:ℚ_[p])⁻¹)^(2*g+1)+(c:ℚ_[p]))
    (h₁ : v^2=u*(1+(c:ℤ_[p])*u^(2*g+1)))
    (h₂ : v'^2=u'*(1+(c:ℤ_[p])*u'^(2*g+1))) :
    let P := freeMixed (2*g+1) i j (freeColumnNumerator w)
    ‖bothInfinityNumerator g (A+2*(2*g)*i) (B+2*(2*g)*j)
      u v u' v' (c:ℤ_[p]) P.support (fun a => (P.coeff a : ℤ_[p]))
      (fun a => a 0) (fun a => a 1) (fun a => a 2) (fun a => a 3)‖ ≤
      (max ‖u'-u‖ ‖v'+v‖)^(m-(i+j)) := by
  intro P
  let e : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  have he : Function.Injective e := Subtype.coe_injective
  have huM : u ∈ IsLocalRing.maximalIdeal ℤ_[p] := PadicInt.mem_nonunits.mpr huSmall
  have hunit := reciprocal_derivative_isUnit_at_boundary g (c:ℤ_[p]) u huM
  have hunF := (hunit.map e).ne_zero
  simp only [map_add, map_mul, map_pow, map_one, map_natCast] at hunF
  let a := u'-u
  let b := v'+v
  have applyIdeal (t : ℤ_[p]) (ha : t ∣ a) (hb : t ∣ b) :
      bothInfinityNumerator g (A+2*(2*g)*i) (B+2*(2*g)*j) u v u' v' (c:ℤ_[p])
       P.support (fun z => (P.coeff z : ℤ_[p]))
       (fun z => z 0) (fun z => z 1) (fun z => z 2) (fun z => z 3) ∈
       (Ideal.span {t})^(m-(i+j)) := by
    have h := actual_mixed_both_infinity_away
      (RingHom.id ℤ_[p]) e he (Ideal.span {t}) m i j c w hN u v y
      (PadicInt.coe_ne_zero.mpr hu) hy hyv (by simpa only [map_intCast, e, PadicInt.Coe.ringHom_apply] using hfield)
      h₁ u' v' (Ideal.mem_span_singleton.mpr ha) (Ideal.mem_span_singleton.mpr hb)
      h₂ hunit hunF
    exact h
  rcases le_total ‖a‖ ‖b‖ with h | h
  · rw [show max ‖u'-u‖ ‖v'+v‖ = ‖b‖ from max_eq_right h]
    exact padic_norm_le_pow_of_mem b _ _ (applyIdeal b (padic_dvd_of_norm_le b a h) (dvd_refl b))
  · rw [show max ‖u'-u‖ ‖v'+v‖ = ‖a‖ from max_eq_left h]
    exact padic_norm_le_pow_of_mem a _ _ (applyIdeal a (dvd_refl a) (padic_dvd_of_norm_le a b h))
end DotFaltActualTensorJet
end

-- FaltActualBadPrimeScale
section
namespace DotFaltBadPrimeScale
open Polynomial
variable {R : Type*} [CommRing R]
theorem centered_polynomial_remainder (P : R[X]) (h0 : P.coeff 0 = 0) :
    ∃ H : R[X], P = C (P.coeff 1)*X+X^2*H := by
  let Q := P - C (P.coeff 1)*X
  have hq : (X:R[X])^2 ∣ Q := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro n hn
    have he : n=0 ∨ n=1 := by omega
    rcases he with rfl|rfl
    · simp [Q,h0,Polynomial.coeff_C_mul,Polynomial.coeff_X]
    · simp [Q,Polynomial.coeff_C_mul,Polynomial.coeff_X]
  obtain ⟨H,hH⟩ := hq
  refine ⟨H,?_⟩
  have he : P-C (P.coeff 1)*X=X^2*H := hH
  linear_combination he
theorem scaled_separated_equation (p u : R) (C₀ a : ℕ) (ha : a ≤ C₀)
    (G H : R[X]) (hG : G.coeff 0 = 0) (hH : H.coeff 0 = 0)
    (hJ : H.coeff 1 = p^a*u) :
    ∃ G₁ H₁ : R[X], G₁.coeff 0 = 0 ∧ ∀ T W : R,
      G.eval (p^(2*C₀+1)*T) + H.eval (p^(C₀+1)*W) =
        p^(a+C₀+1)*(u*W+G₁.eval T+p*(W^2*H₁.eval W)) := by
  have hGX : X ∣ G := Polynomial.X_dvd_iff.mpr hG
  obtain ⟨G₀,hG₀⟩ := hGX
  obtain ⟨H₀,hH₀⟩ := centered_polynomial_remainder H hH
  rw [hJ] at hH₀
  let G₁ : R[X] := Polynomial.C (p^(C₀-a))*X *
    G₀.comp (Polynomial.C (p^(2*C₀+1))*X)
  let H₁ : R[X] := Polynomial.C (p^(C₀-a))*
    H₀.comp (Polynomial.C (p^(C₀+1))*X)
  refine ⟨G₁,H₁,?_ ,?_⟩
  · rw [coeff_zero_eq_eval_zero]
    simp [G₁]
  · intro T W
    have h1 : p^(2*C₀+1) = p^(a+C₀+1)*p^(C₀-a) := by
      rw [←pow_add]
      congr 1
      omega
    have h2 : p^a*p^(C₀+1) = p^(a+C₀+1) := by rw [←pow_add]; congr 1 <;> omega
    have h3 : p^(C₀+1)*p^(C₀+1) = p^(a+C₀+1)*(p*p^(C₀-a)) := by
      rw [←pow_succ',←pow_add,←pow_add]
      congr 1
      omega
    have hGl : G.eval (p^(2*C₀+1)*T) =
        (p^(2*C₀+1)*T)*G₀.eval (p^(2*C₀+1)*T) := by
      conv_lhs => rw [hG₀]
      rw [eval_mul,eval_X]
    have hHl : H.eval (p^(C₀+1)*W) =
        (p^a*u)*(p^(C₀+1)*W)+(p^(C₀+1)*W)^2*H₀.eval (p^(C₀+1)*W) := by
      conv_lhs => rw [hH₀]
      rw [eval_add,eval_mul,eval_mul,eval_C,eval_X,eval_pow,eval_X]
    have hGe : G₁.eval T = p^(C₀-a)*T*G₀.eval (p^(2*C₀+1)*T) := by
      simp only [G₁,eval_mul,eval_C,eval_X,eval_comp]
    have hHe : H₁.eval W = p^(C₀-a)*H₀.eval (p^(C₀+1)*W) := by
      simp only [H₁,eval_mul,eval_C,eval_X,eval_comp]
    rw [hGl,hHl,hGe,hHe]
    linear_combination
      T*G₀.eval (p^(2*C₀+1)*T)*h1 +
      u*W*h2 + W^2*H₀.eval (p^(C₀+1)*W)*h3
theorem scaled_separated_zero_iff [IsDomain R] (p u : R) (hp : p ≠ 0)
    (C₀ a : ℕ) (ha : a ≤ C₀) (G H : R[X])
    (hG : G.coeff 0=0) (hH : H.coeff 0=0) (hJ : H.coeff 1=p^a*u) :
    ∃ G₁ H₁ : R[X], G₁.coeff 0=0 ∧ ∀ T W : R,
      G.eval (p^(2*C₀+1)*T)+H.eval (p^(C₀+1)*W)=0 ↔
        u*W+G₁.eval T+p*(W^2*H₁.eval W)=0 := by
  obtain ⟨G₁,H₁,h₀,h⟩ := scaled_separated_equation p u C₀ a ha G H hG hH hJ
  refine ⟨G₁,H₁,h₀,?_⟩
  intro T W
  rw [h,mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ hp)
end DotFaltBadPrimeScale
end

-- FaltActualBadPrimePicard
section
open Polynomial
namespace DotFaltBadPrimeScale
variable {R : Type*} [CommRing R]
def scaledPicardMap (p uinv b : R) (H : R[X]) (W : R) : R :=
  -uinv*(b+p*(W^2*H.eval W))
theorem scaledPicardStep_dvd (p uinv b : R) (H : R[X])
    (W V : R) (n : ℕ) (h : p^n ∣ W-V) :
    p^(n+1) ∣ scaledPicardMap p uinv b H W-scaledPicardMap p uinv b H V := by
  let H₀ := (X:R[X])^2*H
  obtain ⟨a,ha⟩ := Polynomial.sub_dvd_eval_sub W V H₀
  have ha' : W^2*H.eval W-V^2*H.eval V=(W-V)*a := by
    simpa only [H₀,eval_mul,eval_pow,eval_X] using ha
  obtain ⟨z,hz⟩ := h
  refine ⟨-(uinv*z*a),?_⟩
  have he : scaledPicardMap p uinv b H W-scaledPicardMap p uinv b H V =
      -uinv*p*(W^2*H.eval W-V^2*H.eval V) := by
    unfold scaledPicardMap
    ring
  rw [he,ha',hz,pow_succ]
  ring
theorem scaledPicard_iterate_dvd (p uinv b : R) (H : R[X]) (a : R)
    (n : ℕ) :
    p^n ∣ (scaledPicardMap p uinv b H)^[n+1] a-
        (scaledPicardMap p uinv b H)^[n] a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    rw [Function.iterate_succ_apply'] at ih
    exact scaledPicardStep_dvd p uinv b H _ _ n ih
theorem scaledPicard_later_dvd (p uinv b : R) (H : R[X]) (a : R)
    (n k : ℕ) :
    p^n ∣ (scaledPicardMap p uinv b H)^[n+k] a-
        (scaledPicardMap p uinv b H)^[n] a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := scaledPicard_iterate_dvd p uinv b H a (n+k)
    have hpow : p^n ∣ p^(n+k) := by rw [pow_add]; exact dvd_mul_right _ _
    have hh := dvd_add (hpow.trans hstep) ih
    simpa only [sub_add_sub_cancel,Nat.add_succ] using hh
theorem scaledPicardMap_eval (p uinv : R) (G H V : R[X]) (t : R) :
    (scaledPicardMap (C p) (C uinv) G
      (H.map (C : R →+* R[X])) V).eval t =
    scaledPicardMap p uinv (G.eval t) H (V.eval t) := by
  have he : ((evalRingHom t).comp (C : R →+* R[X])) = RingHom.id R := by
    ext a
    simp
  have hEval : ((H.map (C : R →+* R[X])).eval V).eval t = H.eval (V.eval t) := by
    change (evalRingHom t) (((H.map (C : R →+* R[X])).eval V)) = _
    rw [←Polynomial.eval₂_id, Polynomial.hom_eval₂, Polynomial.eval₂_map,
      RingHom.comp_id, he, Polynomial.eval₂_id] <;> rfl
  unfold scaledPicardMap
  simp only [eval_mul,eval_add,eval_pow,eval_neg,eval_C,hEval] <;> rfl
end DotFaltBadPrimeScale
end

-- FaltActualBadPrimeRestrictedLimit
section
open Polynomial Filter
open scoped Padic Topology
namespace DotFaltBadPrimeScale
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padicPolynomialPicard_high_coeff_dvd (v : ℤ_[p]) (G H : ℤ_[p][X])
    (n N k : ℕ) (hn : n ≤ N)
    (hk : (((scaledPicardMap (Polynomial.C (p:ℤ_[p])) (Polynomial.C v) G
        (H.map Polynomial.C))^[n]) (0 : ℤ_[p][X])).natDegree < k) :
    (p:ℤ_[p])^n ∣
      (((scaledPicardMap (Polynomial.C (p:ℤ_[p])) (Polynomial.C v) G
        (H.map Polynomial.C))^[N]) (0 : ℤ_[p][X])).coeff k := by
  let Φ := scaledPicardMap (Polynomial.C (p:ℤ_[p])) (Polynomial.C v) G (H.map Polynomial.C)
  have hx : (Polynomial.C (p:ℤ_[p]))^n ∣ Φ^[N] 0-Φ^[n] 0 := by
    have h := scaledPicard_later_dvd (Polynomial.C (p:ℤ_[p]))
      (Polynomial.C v) G (H.map Polynomial.C) 0 n (N-n)
    simpa only [Nat.add_sub_of_le hn,Φ] using h
  obtain ⟨Q,hQ⟩ := hx
  have hcoeff := congrArg (fun P : ℤ_[p][X] => P.coeff k) hQ
  rw [Polynomial.coeff_sub, coeff_eq_zero_of_natDegree_lt hk,sub_zero,←map_pow,Polynomial.coeff_C_mul] at hcoeff
  exact ⟨Q.coeff k,hcoeff⟩
private theorem padic_norm_le_of_pow_dvd {z : ℤ_[p]} {n : ℕ}
    (h : (p:ℤ_[p])^n ∣ z) : ‖z‖ ≤ ((p:ℝ)⁻¹)^n := by
  obtain ⟨x,rfl⟩ := h
  rw [norm_mul,norm_pow,PadicInt.norm_p]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one x)
theorem padic_polynomial_limit_restricted (P : ℕ → ℤ_[p][X])
    (hP : ∀ n N : ℕ, n ≤ N → (Polynomial.C (p:ℤ_[p]))^n ∣ P N-P n) :
    ∃ a : ℕ → ℤ_[p],
      (∀ k : ℕ, Tendsto (fun n => (P n).coeff k) atTop (𝓝 (a k))) ∧
      Tendsto a atTop (𝓝 0) ∧
      (∀ n k : ℕ, ‖a k-(P n).coeff k‖ ≤ ((p:ℝ)⁻¹)^n) ∧
      ∀ n k : ℕ, (P n).natDegree < k → ‖a k‖ ≤ ((p:ℝ)⁻¹)^n := by
  let ρ : ℝ := (p:ℝ)⁻¹
  have hρ₀ : 0 ≤ ρ := by positivity
  have hρ₁ : ρ < 1 := by
    exact inv_lt_one_of_one_lt₀ (show (1:ℝ)<p by exact_mod_cast (Fact.out : Nat.Prime p).one_lt)
  have hpow : Tendsto (fun n : ℕ => ρ^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁
  have hn (n N k : ℕ) (h : n ≤ N) :
      ‖(P N).coeff k-(P n).coeff k‖ ≤ ρ^n := by
    obtain ⟨Q,hQ⟩ := hP n N h
    have he := congrArg (fun P : ℤ_[p][X] => P.coeff k) hQ
    rw [Polynomial.coeff_sub,←map_pow,Polynomial.coeff_C_mul] at he
    exact padic_norm_le_of_pow_dvd ⟨Q.coeff k,he⟩
  have hc (k : ℕ) : CauchySeq fun n => (P n).coeff k := by
    apply cauchySeq_iff_le_tendsto_0.mpr
    refine ⟨fun n => 2*ρ^n,fun n => by positivity,?_,?_⟩
    · intro n m N hn' hm'
      have he₁ : dist ((P n).coeff k) ((P N).coeff k) ≤ ρ^N := by
        rw [dist_eq_norm]; exact hn N n k hn'
      have he₂ : dist ((P N).coeff k) ((P m).coeff k) ≤ ρ^N := by
        rw [dist_comm,dist_eq_norm]; exact hn N m k hm'
      have hh := dist_triangle ((P n).coeff k) ((P N).coeff k) ((P m).coeff k)
      linarith
    · simpa only [mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 (2:ℝ))).mul hpow
  choose a ha using fun k => cauchySeq_tendsto_of_complete (hc k)
  have hnear (n k : ℕ) : ‖a k-(P n).coeff k‖ ≤ ρ^n := by
    have hlim : Tendsto (fun N => ‖(P N).coeff k-(P n).coeff k‖) atTop
        (𝓝 ‖a k-(P n).coeff k‖) := (ha k).sub tendsto_const_nhds |>.norm
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop n] with N hN
    exact hn n N k hN
  have htail (n k : ℕ) (hk : (P n).natDegree < k) : ‖a k‖ ≤ ρ^n := by
    simpa only [coeff_eq_zero_of_natDegree_lt hk,sub_zero] using hnear n k
  refine ⟨a,ha,?_,hnear,htail⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hpow ε hε
  have hNr : ρ^N < ε := by
    have h := hN N le_rfl
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (pow_nonneg hρ₀ N)] at h
    exact h
  refine ⟨(P N).natDegree+1,fun k hk => ?_⟩
  rw [dist_eq_norm,sub_zero]
  exact (htail N k (by omega)).trans_lt hNr
end DotFaltBadPrimeScale
end

-- FaltActualBadPrimePadicConvergence
section
open Polynomial Filter
open scoped Padic Topology NNReal
namespace DotFaltBadPrimeScale
variable {p : ℕ} [Fact (Nat.Prime p)]
private noncomputable def padicPicardConstant (p : ℕ) : ℝ≥0 :=
  ⟨(p:ℝ)⁻¹,by positivity⟩
private theorem padicPicard_contracting (uinv b : ℤ_[p]) (H : ℤ_[p][X]) :
    ContractingWith (padicPicardConstant p) (scaledPicardMap (p:ℤ_[p]) uinv b H) := by
  refine ⟨?_,LipschitzWith.of_dist_le_mul ?_⟩
  · change (p:ℝ)⁻¹ < 1
    have hp : (1:ℝ)<p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
    exact inv_lt_one_of_one_lt₀ hp
  · intro W V
    let H₀ := (X:ℤ_[p][X])^2*H
    obtain ⟨a,ha⟩ := Polynomial.sub_dvd_eval_sub W V H₀
    have he : W^2*H.eval W-V^2*H.eval V=(W-V)*a := by
      simpa only [H₀,eval_mul,eval_pow,eval_X] using ha
    have hh : scaledPicardMap (p:ℤ_[p]) uinv b H W-scaledPicardMap (p:ℤ_[p]) uinv b H V =
      (p:ℤ_[p])*(W-V)*(-uinv*a) := by
      unfold scaledPicardMap
      linear_combination -(p:ℤ_[p])*uinv*he
    rw [dist_eq_norm,dist_eq_norm,hh,norm_mul,norm_mul,PadicInt.norm_p]
    exact mul_le_of_le_one_right (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) (norm_nonneg (W-V))) (PadicInt.norm_le_one _)
theorem padicPicard_exists_converges (u v : ℤ_[p]) (hu : u*v=1) (b : ℤ_[p])
    (H : ℤ_[p][X]) :
    ∃ W : ℤ_[p], u*W+b+(p:ℤ_[p])*(W^2*H.eval W)=0 ∧
      (∀ W' : ℤ_[p], u*W'+b+(p:ℤ_[p])*(W'^2*H.eval W')=0 → W'=W) ∧
      Tendsto (fun n : ℕ => (scaledPicardMap (p:ℤ_[p]) v b H)^[n] 0) atTop (𝓝 W) ∧
      ∀ n : ℕ, ‖(scaledPicardMap (p:ℤ_[p]) v b H)^[n] 0-W‖ ≤ ((p:ℝ)⁻¹)^n := by
  let f := scaledPicardMap (p:ℤ_[p]) v b H
  let K := padicPicardConstant (p := p)
  have hf : ContractingWith K f := padicPicard_contracting v b H
  let W := ContractingWith.fixedPoint f hf
  have hW : f W=W := hf.fixedPoint_isFixedPt
  have hzero : u*W+b+(p:ℤ_[p])*(W^2*H.eval W)=0 := by
    change -v*(b+(p:ℤ_[p])*(W^2*H.eval W))=W at hW
    linear_combination -u*hW-(b+(p:ℤ_[p])*(W^2*H.eval W))*hu
  refine ⟨W,hzero,?_,hf.tendsto_iterate_fixedPoint 0,?_⟩
  · intro W' hw'
    apply hf.fixedPoint_unique
    change -v*(b+(p:ℤ_[p])*(W'^2*H.eval W'))=W'
    linear_combination -v*hw'+W'*hu
  · intro n
    change dist (f^[n] 0) W ≤ (K:ℝ)^n
    have h0 : dist (0:ℤ_[p]) W ≤ 1 := by
      rw [dist_eq_norm,zero_sub,norm_neg]
      exact PadicInt.norm_le_one _
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ']
      have h := hf.toLipschitzWith.dist_le_mul (f^[n] 0) W
      rw [hW] at h
      exact h.trans (mul_le_mul_of_nonneg_left ih K.coe_nonneg)
end DotFaltBadPrimeScale
end

-- FaltActualBadPrimeRestrictedEval
section
open Polynomial Filter
open scoped Padic Topology BigOperators
namespace DotFaltBadPrimeScale
variable {p : ℕ} [Fact (Nat.Prime p)]
private theorem padicRestricted_summable (a : ℕ → ℤ_[p]) (ha : Tendsto a atTop (𝓝 0))
    (t : ℤ_[p]) : Summable fun k => a k*t^k := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero,Nat.cofinite_eq_atTop]
  refine squeeze_zero (g := fun k : ℕ => ‖a k‖) (fun _ => norm_nonneg _) (fun k => ?_) ?_
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
  · exact tendsto_zero_iff_norm_tendsto_zero.mp ha
private theorem padicPolynomial_hasSum (P : ℤ_[p][X]) (t : ℤ_[p]) :
    HasSum (fun k => P.coeff k*t^k) (P.eval t) := by
  rw [Polynomial.eval_eq_sum,Polynomial.sum]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  rw [Polynomial.notMem_support_iff.mp hk,zero_mul]
theorem padicRestricted_eval_approximation (a : ℕ → ℤ_[p])
    (ha : Tendsto a atTop (𝓝 0)) (P : ℕ → ℤ_[p][X])
    (hclose : ∀ n k : ℕ, ‖a k-(P n).coeff k‖ ≤ ((p:ℝ)⁻¹)^n) (t : ℤ_[p]) :
    Summable (fun k => a k*t^k) ∧
      ∀ n : ℕ, ‖(∑' k, a k*t^k) - (P n).eval t‖ ≤ ((p:ℝ)⁻¹)^n := by
  have hsum := padicRestricted_summable a ha t
  refine ⟨hsum,?_⟩
  intro n
  have hs := hsum.hasSum.sub (padicPolynomial_hasSum (P n) t)
  rw [←hs.tsum_eq]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro k
  change ‖a k*t^k-(P n).coeff k*t^k‖ ≤ _
  rw [←sub_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hclose n k)
theorem padicPicard_restricted_branch
    (u v : ℤ_[p]) (hu : u*v=1) (G H : ℤ_[p][X]) :
    ∃ a : ℕ → ℤ_[p],
      Tendsto a atTop (𝓝 0) ∧ ∀ t : ℤ_[p],
        Summable (fun k => a k*t^k) ∧
        let W := ∑' k, a k*t^k
        u*W+G.eval t+(p:ℤ_[p])*(W^2*H.eval W)=0 := by
  let Φ := scaledPicardMap (Polynomial.C (p:ℤ_[p])) (Polynomial.C v) G (H.map Polynomial.C)
  let P := fun n : ℕ => Φ^[n] (0 : ℤ_[p][X])
  have hP (n N : ℕ) (hn : n ≤ N) : (Polynomial.C (p:ℤ_[p]))^n ∣ P N-P n := by
    have he := scaledPicard_later_dvd (Polynomial.C (p:ℤ_[p])) (Polynomial.C v)
      G (H.map Polynomial.C) 0 n (N-n)
    simpa only [P,Φ,Nat.add_sub_of_le hn] using he
  obtain ⟨a,_,ha,hnear,_⟩ := padic_polynomial_limit_restricted P hP
  refine ⟨a,ha,?_⟩
  intro t
  obtain ⟨hS,happ⟩ := padicRestricted_eval_approximation a ha P hnear t
  refine ⟨hS,?_⟩
  dsimp only
  let f := scaledPicardMap (p:ℤ_[p]) v (G.eval t) H
  have hEval (n : ℕ) : (P n).eval t = f^[n] 0 := by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      change (Φ^[n+1] 0).eval t=f^[n+1] 0
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change (scaledPicardMap (Polynomial.C (p:ℤ_[p])) (Polynomial.C v) G
        (H.map Polynomial.C) (P n)).eval t = _
      rw [scaledPicardMap_eval,ih]
  obtain ⟨W,hW,_,hWlim,_⟩ := padicPicard_exists_converges u v hu (G.eval t) H
  let ρ : ℝ := (p:ℝ)⁻¹
  have hρ₀ : 0 ≤ ρ := by positivity
  have hρ₁ : ρ < 1 := by
    exact inv_lt_one_of_one_lt₀ (show (1:ℝ)<p by exact_mod_cast (Fact.out : Nat.Prime p).one_lt)
  have hρ : Tendsto (fun n : ℕ => ρ^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁
  have hlim : Tendsto (fun n => (P n).eval t) atTop (𝓝 (∑' k, a k*t^k)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ hρ
    intro n
    rw [dist_comm,dist_eq_norm]
    exact happ n
  have he : (∑' k, a k*t^k) = W := tendsto_nhds_unique hlim (by simpa only [hEval,f] using hWlim)
  rw [he]
  exact hW
theorem padicRestricted_order_bound (a : ℕ → ℤ_[p]) (ha : Tendsto a atTop (𝓝 0))
    (m : ℕ) (hm : ∀ k < m, a k = 0) (t : ℤ_[p]) :
    ‖∑' k, a k*t^k‖ ≤ ‖t‖^m := by
  have hs := padicRestricted_summable a ha t
  rw [←hs.sum_add_tsum_nat_add m,show (∑ k ∈ Finset.range m, a k*t^k) = 0 by
    apply Finset.sum_eq_zero
    intro k hk
    rw [hm k (Finset.mem_range.mp hk),zero_mul],zero_add]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro k
  rw [norm_mul,norm_pow,pow_add]
  have h₀ : ‖a (k+m)‖ ≤ 1 := PadicInt.norm_le_one _
  have ht : ‖t‖^k ≤ 1 := by simpa only [one_pow] using
    (pow_le_pow_left₀ (norm_nonneg t) (PadicInt.norm_le_one t) k)
  calc
    _ = (‖a (k+m)‖*‖t‖^k)*‖t‖^m := by ring
    _ ≤ 1*‖t‖^m := mul_le_mul_of_nonneg_right
      (by simpa using mul_le_mul h₀ ht (pow_nonneg (norm_nonneg t) k) zero_le_one) (pow_nonneg (norm_nonneg t) _)
    _ = _ := one_mul _
end DotFaltBadPrimeScale
end

-- FaltBadPrimeRestrictedComposition
section
open Polynomial Filter
open scoped Padic Topology
namespace DotFaltBadPrimeScale
theorem scaledPicard_fixedPoint_dvd {R : Type*} [CommRing R]
    (p v G : R) (H : R[X]) (W : R)
    (hW : scaledPicardMap p v G H W = W) (n : ℕ) :
    p^n ∣ W - (scaledPicardMap p v G H)^[n] 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have he := scaledPicardStep_dvd p v G H W
      ((scaledPicardMap p v G H)^[n] 0) n ih
    rwa [hW] at he
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_restricted_poly_substitution
    (P : ℕ → ℤ_[p][X])
    (hP : ∀ n N : ℕ, n ≤ N → (C (p:ℤ_[p]))^n ∣ P N-P n)
    (W : ℤ_[p] → ℤ_[p])
    (hW : ∀ t : ℤ_[p], Tendsto (fun n => (P n).eval t) atTop (𝓝 (W t)))
    (F : (ℤ_[p][X])[X]) :
    ∃ a : ℕ → ℤ_[p],
      (∀ k, Tendsto (fun n => (F.eval (P n)).coeff k) atTop (𝓝 (a k))) ∧
      Tendsto a atTop (𝓝 0) ∧
      ∀ t : ℤ_[p], Summable (fun k => a k*t^k) ∧
        (∑' k, a k*t^k) = (F.map (evalRingHom t)).eval (W t) := by
  let Q : ℕ → ℤ_[p][X] := fun n => F.eval (P n)
  have hQ (n N : ℕ) (hn : n ≤ N) : (C (p:ℤ_[p]))^n ∣ Q N-Q n :=
    (hP n N hn).trans (Polynomial.sub_dvd_eval_sub (P N) (P n) F)
  obtain ⟨a,hcoeff,ha,hnear,_⟩ := padic_polynomial_limit_restricted Q hQ
  refine ⟨a,hcoeff,ha,?_⟩
  intro t
  obtain ⟨hS,herr⟩ := padicRestricted_eval_approximation a ha Q hnear t
  refine ⟨hS,?_⟩
  have hEval (n : ℕ) : (Q n).eval t = (F.map (evalRingHom t)).eval ((P n).eval t) := by
    change (evalRingHom t) (F.eval (P n)) = _
    exact (Polynomial.eval_map_apply (f := evalRingHom t) (p := F) (P n)).symm
  have hscalar : Tendsto (fun n => (Q n).eval t) atTop
      (𝓝 ((F.map (evalRingHom t)).eval (W t))) := by
    simpa only [hEval, Function.comp_def] using ((F.map (evalRingHom t)).continuous.tendsto (W t)).comp (hW t)
  have hp₁ : (1:ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hρ : Tendsto (fun n : ℕ => ((p:ℝ)⁻¹)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp₁)
  have hlim : Tendsto (fun n => (Q n).eval t) atTop (𝓝 (∑' k, a k*t^k)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ hρ
    intro n
    rw [dist_comm,dist_eq_norm]
    exact herr n
  exact tendsto_nhds_unique hlim hscalar
end DotFaltBadPrimeScale
end
