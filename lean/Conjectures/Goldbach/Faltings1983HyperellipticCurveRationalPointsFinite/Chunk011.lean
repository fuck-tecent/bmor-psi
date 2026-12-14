import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk010

-- FaltActualAntidiagonalVerticalMembership
section
namespace DotFaltActualAntidiagonal
open Polynomial DotFaltAuxiliarySection DotFaltActualInfinityJet
variable {S R : Type*} [CommRing S] [CommRing R]
theorem series_trunc_quot (m : ℕ) (U : PowerSeries S) :
    Ideal.Quotient.mk (coefficientTail S m) ((PowerSeries.trunc m U : S[X]) : PowerSeries S) =
      Ideal.Quotient.mk (coefficientTail S m) U := by
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro n hn
  rw [map_sub,PowerSeries.coeff_coe_trunc_of_lt hn,sub_self]
theorem poly_dvd_of_zero_tail (m : ℕ) (P : S[X])
    (h : Ideal.Quotient.mk (coefficientTail S m) (P : PowerSeries S) = 0) :
    (X:S[X])^m ∣ P := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro n hn
  have hp : (PowerSeries.X : PowerSeries S)^m ∣ (P : PowerSeries S) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  simpa only [Polynomial.coeff_coe] using (PowerSeries.X_pow_dvd_iff.mp hp) n hn
theorem vertical_curve_trunc_dvd (d m : ℕ) (c y₁ : S) (U : PowerSeries S)
    (hU : U^d+PowerSeries.C c = (PowerSeries.C (-y₁)+PowerSeries.X)^2) :
    (X:S[X])^m ∣ (PowerSeries.trunc m U)^d+C c-(C (-y₁)+X)^2 := by
  apply poly_dvd_of_zero_tail
  rw [Polynomial.coe_sub,Polynomial.coe_add,Polynomial.coe_pow,Polynomial.coe_pow,
    Polynomial.coe_add,Polynomial.coe_C,Polynomial.coe_C,Polynomial.coe_X]
  let H := Ideal.Quotient.mk (coefficientTail S m)
  change H ((((PowerSeries.trunc m U : S[X]) : PowerSeries S)^d+PowerSeries.C c) -
    (PowerSeries.C (-y₁)+PowerSeries.X)^2)=0
  have htr : H ((PowerSeries.trunc m U : S[X]) : PowerSeries S) = H U :=
    series_trunc_quot m U
  rw [map_sub,map_add,map_pow,htr,←map_pow,←map_add,hU,sub_self]
theorem vertical_numerator_trunc_dvd (m : ℕ) (x₁ y₁ : S) (U : PowerSeries S)
    {I : Type*} (T : Finset I) (α : I → S) (i j r s : I → ℕ)
    (hU : PowerSeries.X^m ∣ (∑ a ∈ T, PowerSeries.C (α a) *
      (PowerSeries.C x₁)^(i a)*(PowerSeries.C y₁)^(j a)*U^(r a)*
      (PowerSeries.C (-y₁)+PowerSeries.X)^(s a) : PowerSeries S)) :
    (X:S[X])^m ∣ (∑ a ∈ T, C (α a)*(C x₁)^(i a)*(C y₁)^(j a)*
      (PowerSeries.trunc m U)^(r a)*(C (-y₁)+X)^(s a) : S[X]) := by
  let H := Ideal.Quotient.mk (coefficientTail S m)
  have htr : H ((PowerSeries.trunc m U : S[X]) : PowerSeries S) = H U :=
    series_trunc_quot m U
  let E := H.comp (Polynomial.coeToPowerSeries.ringHom : S[X] →+* PowerSeries S)
  let V : PowerSeries S := ∑ a ∈ T, PowerSeries.C (α a) *
    (PowerSeries.C x₁)^(i a)*(PowerSeries.C y₁)^(j a)*U^(r a)*
    (PowerSeries.C (-y₁)+PowerSeries.X)^(s a)
  have hv : H V = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hU)
  apply poly_dvd_of_zero_tail
  change E _ = 0
  rw [←hv]
  unfold V
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [E,map_mul,map_pow,map_add,RingHom.comp_apply,
    Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C,Polynomial.coe_X,htr]
theorem eval₂_dvd_mem_power (f : S →+* R) (I : Ideal R) {δ : R}
    (hδ : δ ∈ I) (m : ℕ) {P : S[X]} (hP : X^m ∣ P) :
    P.eval₂ f δ ∈ I^m := by
  obtain ⟨W,hW⟩ := hP
  rw [hW,eval₂_mul,eval₂_pow,eval₂_X]
  exact (I^m).mul_mem_right _ (Ideal.pow_mem_pow hδ m)
theorem eval₂_residue_zero (f : S →+* R) (I : Ideal R)
    (δ : R) (hδ : δ ∈ I) (P : S[X]) :
    Ideal.Quotient.mk I (P.eval₂ f δ) = Ideal.Quotient.mk I (f (P.eval 0)) := by
  let Q := Ideal.Quotient.mk I
  have h0 : Q δ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hδ
  rw [Polynomial.hom_eval₂,h0,←map_zero (Q.comp f),Polynomial.eval₂_at_apply,
    RingHom.comp_apply]
theorem secant_self_again {A : Type*} [CommRing A] (d : ℕ) (x : A) :
    secantSum d x x = (d:A)*x^(d-1) := by
  unfold secantSum
  calc
    _ = ∑ _ ∈ Finset.range d,x^(d-1) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [←pow_add]
      congr 1
      have hl := Finset.mem_range.mp hk
      omega
    _ = _ := by simp [nsmul_eq_mul]
theorem numerator_mem_power_vertical (f : S →+* R) (I : Ideal R)
    (d m : ℕ) (c x₁ y₁ : S) (U : PowerSeries S)
    (hU₀ : U.constantCoeff = x₁)
    (hU : U^d+PowerSeries.C c = (PowerSeries.C (-y₁)+PowerSeries.X)^2)
    (δ x₂ y₂ : R) (hδ : δ ∈ I) (hxI : x₂-f x₁ ∈ I) (hy₂ : y₂=f (-y₁)+δ)
    (hcurve : y₂^2=x₂^d+f c)
    (hJ : IsUnit ((d:R)*(f x₁)^(d-1)))
    {ι : Type*} (T : Finset ι) (α : ι → S) (i j r s : ι → ℕ)
    (hN : PowerSeries.X^m ∣ (∑ a ∈ T, PowerSeries.C (α a) *
      (PowerSeries.C x₁)^(i a)*(PowerSeries.C y₁)^(j a)*U^(r a)*
      (PowerSeries.C (-y₁)+PowerSeries.X)^(s a) : PowerSeries S)) :
    (∑ a ∈ T, f (α a)*(f x₁)^(i a)*(f y₁)^(j a)*x₂^(r a)*y₂^(s a)) ∈ I^m := by
  by_cases hm : m = 0
  · subst m
    simp
  let X₀ := (PowerSeries.trunc m U).eval₂ f δ
  let Q := Ideal.Quotient.mk (I^m)
  let Q₁ := Ideal.Quotient.mk I
  have hX₀ : Q₁ X₀ = Q₁ (f x₁) := by
    change Q₁ ((PowerSeries.trunc m U).eval₂ f δ) = _
    rw [eval₂_residue_zero f I δ hδ,←coeff_zero_eq_eval_zero,
      PowerSeries.coeff_trunc,if_pos (Nat.pos_of_ne_zero hm),
      PowerSeries.coeff_zero_eq_constantCoeff,hU₀]
  have hx₂ : Q₁ x₂ = Q₁ (f x₁) :=
    (Ideal.Quotient.eq).mpr hxI
  have hsecI : secantSum d X₀ x₂ - (d:R)*(f x₁)^(d-1) ∈ I := by
    apply (Ideal.Quotient.eq).mp
    change Q₁ (secantSum d X₀ x₂) = _
    simp only [secantSum,map_sum,map_mul,map_pow,hX₀,hx₂,map_natCast]
    exact secant_self_again d (Q₁ (f x₁))
  have hsecU : IsUnit (Q (secantSum d X₀ x₂)) :=
    unit_mod_ideal_power I m _ _ hJ hsecI
  have hcurve0 : X₀^d+f c-y₂^2 ∈ I^m := by
    have h := eval₂_dvd_mem_power f I hδ m (vertical_curve_trunc_dvd d m c y₁ U hU)
    simpa only [eval₂_sub,eval₂_pow,eval₂_add,eval₂_C,eval₂_X,X₀,hy₂] using h
  have hdiff : Q X₀ = Q x₂ := by
    have hpow : X₀^d-x₂^d ∈ I^m := by
      rw [hcurve] at hcurve0
      convert hcurve0 using 1 <;> ring
    have hzero : Q (secantSum d X₀ x₂) * (Q X₀-Q x₂) = 0 := by
      rw [←map_sub,←map_mul,DotFaltAuxiliarySection.power_difference]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hpow
    obtain ⟨u,hu⟩ := hsecU
    rw [←hu] at hzero
    have he := congrArg (fun z : R ⧸ I^m => (↑(u⁻¹):R ⧸ I^m)*z) hzero
    have hmul : (↑(u⁻¹):R ⧸ I^m)*(u:R ⧸ I^m)=1 := by simp
    rw [←mul_assoc,hmul,one_mul,mul_zero] at he
    exact sub_eq_zero.mp he
  have heval := eval₂_dvd_mem_power f I hδ m
    (vertical_numerator_trunc_dvd m x₁ y₁ U T α i j r s hN)
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr heval
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Q _ = 0
  rw [←hz,eval₂_finsetSum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hxrewrite : Ideal.Quotient.mk (I^m) ((PowerSeries.trunc m U).eval₂ f δ) =
      Ideal.Quotient.mk (I^m) x₂ := hdiff
  simp only [eval₂_mul,eval₂_pow,eval₂_add,eval₂_C,eval₂_X,map_mul,map_pow,
    Q,hxrewrite,← hy₂]
end DotFaltActualAntidiagonal
end

-- FaltActualAntidiagonalActualVertical
section
namespace DotFaltActualInfinityJet
open Polynomial DotFaltOverlap
variable {F : Type*} [Field F] [CharZero F]
theorem actual_vertical_numerator_away (g m : ℕ) (c : ℚ)
    (f : A (affine g c) →+* F) (hf : Function.Injective f)
    (hy : f (y (affine g c)) ≠ 0)
    (hJ : f ((derivative (affine g c)).eval₂ (k (affine g c)) (x (affine g c))) ≠ 0)
    {I : Type*} (T : Finset I) (α : I → A (affine g c)) (i j r s : I → ℕ)
    (hrows : ∀ n < m,
      (finiteAffineNumerator (2*g+1) m (x (affine g c)) (y (affine g c))
        T α i j r s).coeff n = 0) :
    let P := affine g c
    let J := (derivative P).eval₂ (k P) (x P)
    let S := Localization.Away J
    let L := algebraMap (A P) S
    ∃ U : PowerSeries S, U.constantCoeff = L (x P) ∧
      U^(2*g+1) + PowerSeries.C (L (k P c)) =
        (PowerSeries.C (-L (y P)) + PowerSeries.X)^2 ∧
      PowerSeries.X^m ∣ (∑ a ∈ T, PowerSeries.C (L (α a)) *
        (PowerSeries.C (L (x P)))^(i a) * (PowerSeries.C (L (y P)))^(j a) *
        U^(r a) * (PowerSeries.C (-L (y P)) + PowerSeries.X)^(s a) : PowerSeries S) := by
  dsimp only
  let P := affine g c
  let R := A P
  let x₀ : R := x P
  let y₀ : R := y P
  let c₀ : R := k P c
  let d := 2*g+1
  let G : R[X] := X^d + C c₀
  let J : R := (derivative P).eval₂ (k P) x₀
  have hGJ : G.derivative.eval x₀ = J := by
    have hmap : P.map (k P) = G := by
      change (((X : ℚ[X])^d+C c).map (k P)) = X^d+C (k P c)
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [← hmap, Polynomial.derivative_map, Polynomial.eval_map] <;> rfl
  have hcurve : y₀^2 = x₀^d+c₀ := by
    have hr := relation P
    change y₀^2 = (X^d+C c).eval₂ (k P) x₀ at hr
    simpa only [eval₂_add,eval₂_pow,eval₂_X,eval₂_C] using hr
  have hRG : G.eval x₀ = y₀^2 := by simpa [G] using hcurve.symm
  let S := Localization.Away J
  have : IsLocalization.Away (G.derivative.eval x₀) S := by rw [hGJ]; infer_instance
  let inS := algebraMap R S
  let L : S →+* F := IsLocalization.Away.lift J (g := f) (isUnit_iff_ne_zero.mpr hJ)
  have hL (a : R) : L (inS a) = f a := IsLocalization.Away.lift_eq J _ _
  have hRG' : G.eval x₀ = (-y₀)^2 := by simpa only [neg_sq] using hRG
  obtain ⟨U,hU,hV,_⟩ := DotFaltInfinityJet.implicit_chart_series_away G x₀ (-y₀) hRG' S
  let U' : PowerSeries F := U.map L
  let V : PowerSeries S := PowerSeries.C (-inS y₀)+PowerSeries.X
  let V' : PowerSeries F := PowerSeries.C (-f y₀)+PowerSeries.X
  have hU' : U'.constantCoeff = f x₀ := by
    change PowerSeries.constantCoeff (PowerSeries.map L U) = f x₀
    rw [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff,hU,hL]
  have hV' : V'^2 = U'^d+PowerSeries.C (f c₀) := by
    have hh : U^d+PowerSeries.C (inS c₀) = V^2 := by
      have hconst (z : S) : (algebraMap S (PowerSeries S)) z = PowerSeries.C z := rfl
      simpa only [G,V,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
        Polynomial.map_C,map_add,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,
        map_neg,hconst] using hV
    have he := congrArg (PowerSeries.map L) hh.symm
    simpa only [V,V',U',map_add,map_mul,map_pow,PowerSeries.map_C,
      PowerSeries.map_X,map_neg,hL] using he
  let G' : F[X] := X^d+C (f c₀)
  have hG' : Polynomial.aeval U' G' = (PowerSeries.C (-f y₀)+PowerSeries.X)^2 := by
    have hconst (z : F) : (algebraMap F (PowerSeries F)) z = PowerSeries.C z := rfl
    simpa only [G',V',map_add,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,hconst] using hV'.symm
  have hJ' : G'.derivative.eval (f x₀) = f J := by
    rw [← hGJ]
    simp [G',G,Polynomial.derivative_X_pow,Polynomial.eval_mul, map_mul,map_pow]
  have hcurve' : (f y₀)^2 = (f x₀)^d+f c₀ := by
    simpa only [map_pow,map_add] using congrArg f hcurve
  let τ := PowerSeries.C ((4*(f y₀)^2)⁻¹)*(U'-PowerSeries.C (f x₀))
  have ht : PowerSeries.constantCoeff τ = 0 ∧
      PowerSeries.coeff 1 τ = ((-(2*f y₀))*f J)⁻¹ := by
    simpa only [τ,hJ'] using
      finite_branch_scaled_parameter G' U' (f x₀) (f y₀) hU' hG' hy (by rw [hJ']; exact hJ)
  let N := finiteAffineNumerator d m x₀ y₀ T α i j r s
  let A₀ : PowerSeries F :=
    ∑ a ∈ T, PowerSeries.C (f (α a)) * (PowerSeries.C (f x₀))^(i a) *
      (PowerSeries.C (f y₀))^(j a) * (scaledAffineX (f x₀) (f y₀))^(r a) *
      (scaledAffineY d (f x₀) (f y₀))^(s a)
  have hcoeff (n : ℕ) (hn : n ≤ m) : f (N.coeff n) = A₀.coeff n :=
    finiteAffineNumerator_coeff_map f d m n x₀ y₀ hn T α i j r s
  have hvanish : PowerSeries.X^m ∣ A₀ := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro n hn
    rw [← hcoeff n hn.le]
    change f ((finiteAffineNumerator (2*g+1) m (x P) (y P) T α i j r s).coeff n) = 0
    rw [hrows n hn,map_zero]
  let B₀ : PowerSeries S :=
    ∑ a ∈ T, PowerSeries.C (inS (α a)) * (PowerSeries.C (inS x₀))^(i a) *
      (PowerSeries.C (inS y₀))^(j a) * U^(r a) * V^(s a)
  have hBmatch : B₀.map L = A₀.subst τ := by
    have hm := scaledAffine_numerator_matches d (f c₀) (f x₀) (f y₀)
      hy hcurve' U' V' hU' (by simp [V']) hV' T (f ∘ α) i j r s
    rw [show A₀.subst τ = _ from hm]
    change PowerSeries.map L B₀ = _
    simp only [B₀,V,U',V',map_sum,map_mul,map_pow,map_add,PowerSeries.map_C,
      PowerSeries.map_X,map_neg,hL,Function.comp_apply]
  have hUcurve : U^d+PowerSeries.C (inS c₀) = V^2 := by
    have hconst (z : S) : (algebraMap S (PowerSeries S)) z = PowerSeries.C z := rfl
    simpa only [G,V,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_C,map_add,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,
      map_neg,hconst] using hV
  have hLi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro z hz
    obtain ⟨e,b,hb⟩ := IsLocalization.Away.surj J z
    have hh := congrArg L hb
    simp only [map_mul,map_pow] at hh
    change L z * (L (inS J))^e = L (inS b) at hh
    rw [hz,zero_mul,hL] at hh
    have hb0 : b = 0 := hf (hh.symm.trans (map_zero f).symm)
    rw [hb0,map_zero] at hb
    have hunit : IsUnit ((inS J)^e) := by
      exact (IsLocalization.Away.algebraMap_isUnit J).pow e
    obtain ⟨u,hu⟩ := hunit
    rw [←hu] at hb
    calc
      z = (z * (u:S)) * (↑(u⁻¹) : S) := by simp [mul_assoc]
      _ = 0 := by rw [hb,zero_mul]
  refine ⟨U,hU,hUcurve,?_⟩
  change PowerSeries.X^m ∣ B₀
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro n hn
  apply hLi
  rw [←PowerSeries.coeff_map,hBmatch,map_zero]
  obtain ⟨Z,hZ⟩ := hvanish
  let hτ := PowerSeries.HasSubst.of_constantCoeff_zero ht.1
  have hdiv : PowerSeries.X^m ∣ A₀.subst τ := by
    have htDiv : PowerSeries.X ∣ τ := by
      suffices PowerSeries.X^1 ∣ τ by simpa using this
      apply PowerSeries.X_pow_dvd_iff.mpr
      intro i hi
      have hi0 : i = 0 := by omega
      rw [hi0,PowerSeries.coeff_zero_eq_constantCoeff,ht.1]
    have he : A₀.subst τ = τ^m * Z.subst τ := by
      rw [hZ,PowerSeries.subst_mul hτ,PowerSeries.subst_pow hτ,PowerSeries.subst_X hτ]
    rw [he]
    exact (pow_dvd_pow_of_dvd htDiv m).trans (dvd_mul_right _ _)
  exact PowerSeries.X_pow_dvd_iff.mp hdiv n hn
end DotFaltActualInfinityJet
end

-- FaltActualAntidiagonalTwoCover
section
namespace DotFaltActualAntidiagonal
open Polynomial DotFaltOverlap DotFaltActualInfinityJet
theorem actual_numerator_mem_antidiagonal_ideal_power
    {K R : Type*} [Field K] [CharZero K] [CommRing R]
    (g m : ℕ) (c : ℚ) (hc : c ≠ 0)
    (kF : A (affine g c) →+* K) (hkF : Function.Injective kF)
    (hy : kF (y (affine g c)) ≠ 0)
    (hJ : kF ((derivative (affine g c)).eval₂ (k (affine g c)) (x (affine g c))) ≠ 0)
    (f : A (affine g c) →+* R) (I : Ideal R)
    (x₂ y₂ : R) (hxI : x₂-f (x (affine g c)) ∈ I)
    (hyI : y₂+f (y (affine g c)) ∈ I)
    (h₂ : y₂^2=x₂^(2*g+1)+f (k (affine g c) c))
    {ι : Type*} (T : Finset ι) (α : ι → A (affine g c)) (i j r s : ι → ℕ)
    (hrows : ∀ n < m,
      (finiteAffineNumerator (2*g+1) m (x (affine g c)) (y (affine g c))
        T α i j r s).coeff n = 0) :
    (∑ a ∈ T, f (α a)*(f (x (affine g c)))^(i a)*
      (f (y (affine g c)))^(j a)*x₂^(r a)*y₂^(s a)) ∈ I^m := by
  let P := affine g c
  let R₀ := A P
  let d := 2*g+1
  let x₁ : R₀ := x P
  let y₁ : R₀ := y P
  let c₁ : R₀ := k P c
  let J : R₀ := (derivative P).eval₂ (k P) x₁
  let a := f (-(2*y₁))
  let b := f J
  have hab : IsCoprime a b := (DotFaltBranchCancellation.affine_coprime g c hc).map f
  have heq : y₁^2 = x₁^d+c₁ := by
    have h := relation P
    change y₁^2 = (X^d+C c).eval₂ (k P) x₁ at h
    simpa only [eval₂_add,eval₂_pow,eval₂_X,eval₂_C] using h
  have hJ_eq : J = (d:R₀)*x₁^(d-1) := by
    have hder : derivative P = Polynomial.C (d:ℚ) * X^(d-1) := by
      change derivative (X^d + C c : ℚ[X]) = _
      rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero,
        Polynomial.derivative_X_pow]
    change eval₂ (k P) x₁ (derivative P) = _
    rw [hder, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_natCast]
  apply ideal_mem_of_comaximal_away (I^m) a b _ hab
  · let E := Localization.Away a
    let l := algebraMap R E
    let f' := l.comp f
    let I' := Ideal.map l I
    have hua : IsUnit (f' (-(2*y₁))) := IsLocalization.Away.algebraMap_isUnit a
    have hscale : f' (4*y₁^2) = (f' (-(2*y₁)))^2 := by
      rw [←map_pow]
      congr 1
      ring
    obtain ⟨v,hv⟩ := (hscale.symm ▸ hua.pow 2 : IsUnit (f' (4*y₁^2)))
    let t := (↑(v⁻¹) : E)*(l x₂-f' x₁)
    have hx : l x₂-f' x₁ ∈ I' := by
      change l x₂-l (f (x (affine g c))) ∈ Ideal.map l I
      exact map_sub l x₂ (f (x (affine g c))) ▸ Ideal.mem_map_of_mem l hxI
    have ht : t ∈ I' := I'.mul_mem_left _ hx
    have hx' : l x₂ = f' x₁+f' (4*y₁^2)*t := by
      rw [←hv]
      simp [t,←mul_assoc]
    have hy' : l y₂+f' y₁ ∈ I' := by
      change l y₂+l (f (y (affine g c))) ∈ Ideal.map l I
      exact map_add l y₂ (f (y (affine g c))) ▸ Ideal.mem_map_of_mem l hyI
    have hcurve : (l y₂)^2 = (l x₂)^d+f' c₁ := by
      simpa only [map_pow,map_add,f',RingHom.comp_apply,P,c₁,d] using congrArg l h₂
    have hN : X^m ∣ finiteAffineNumerator d m x₁ y₁ T α i j r s :=
      Polynomial.X_pow_dvd_iff.mpr hrows
    have h := numerator_mem_power_off_branch f' I' d m c₁ x₁ y₁ hua heq t
      (l x₂) (l y₂) ht hy' hx' hcurve T α i j r s hN
    rw [Ideal.map_pow]
    simpa only [f',RingHom.comp_apply,map_sum,map_mul,map_pow] using h
  · let E := Localization.Away b
    let l := algebraMap R E
    let S := Localization.Away J
    let e := algebraMap R₀ S
    let F : S →+* E := IsLocalization.Away.lift J (g := l.comp f)
      (IsLocalization.Away.algebraMap_isUnit b)
    let I' := Ideal.map l I
    have hF (z : R₀) : F (e z) = l (f z) := IsLocalization.Away.lift_eq J _ _
    obtain ⟨U,hU₀,hU,hN⟩ :=
      actual_vertical_numerator_away g m c kF hkF hy hJ T α i j r s hrows
    have hx : l x₂-F (e x₁) ∈ I' := by
      rw [hF]
      simpa only [map_sub] using Ideal.mem_map_of_mem l hxI
    have hδ : l (y₂+f y₁) ∈ I' := Ideal.mem_map_of_mem l hyI
    have hδeq : l y₂ = F (-(e y₁))+l (y₂+f y₁) := by
      rw [map_neg,hF,map_add]
      abel
    have hcurve : (l y₂)^2 = (l x₂)^d+F (e c₁) := by
      rw [hF]
      simpa only [map_pow,map_add] using congrArg l h₂
    have hJ' : IsUnit ((d:E)*(F (e x₁))^(d-1)) := by
      rw [hF,←map_pow,←map_natCast l,←map_mul,←map_pow,←map_natCast f,←map_mul,←hJ_eq]
      exact IsLocalization.Away.algebraMap_isUnit b
    have h := numerator_mem_power_vertical F I' d m (e c₁) (e x₁) (e y₁)
      U hU₀ hU (l (y₂+f y₁)) (l x₂) (l y₂) hδ hx hδeq hcurve hJ'
      T (e ∘ α) i j r s hN
    rw [Ideal.map_pow]
    simpa only [Function.comp_apply,hF,map_sum,map_mul,map_pow] using h
end DotFaltActualAntidiagonal
end

-- FaltGenericAffineFieldMap
section
open Polynomial DotFaltOverlap DotFaltActualInfinityJet
namespace DotFaltInfinityField
noncomputable def actualAffineChartToField (g : ℕ) (c : ℚ) :
    A (affine g c) →+* CurveField g c :=
  (affineToInfinityField g c).comp (affineToReduced g c)
theorem actualAffineChartToField_injective (g : ℕ) (c : ℚ) :
    Function.Injective (actualAffineChartToField g c) :=
  (affineToInfinityField_injective g c).comp (affineToReduced_right g c).injective
theorem actualAffineChartToField_y_nonzero (g : ℕ) (c : ℚ) :
    actualAffineChartToField g c (y (affine g c)) ≠ 0 := by
  intro hy
  have h0 := actualAffineChartToField_injective g c
    (hy.trans (map_zero (actualAffineChartToField g c)).symm)
  have he := congrArg (affineToReduced g c) h0
  rw [affineToReduced_Y,map_zero] at he
  have him := congrArg QuadraticAlgebra.im he
  change (1 : ℚ[X]) = 0 at him
  exact one_ne_zero him
private theorem affine_eval_polynomial (P q : ℚ[X]) :
    q.eval₂ (k P) (x P) = AdjoinRoot.of (X^2-C P) q := by
  have h : eval₂RingHom (k P) (x P) = AdjoinRoot.of (X^2-C P) := by
    apply Polynomial.ringHom_ext
    · intro a
      change (C a).eval₂ (k P) (x P) = _
      rw [eval₂_C]
      rfl
    · change X.eval₂ (k P) (x P) = _
      rw [eval₂_X]
      rfl
  exact DFunLike.congr_fun h q
theorem actualAffineChartToField_J_nonzero (g : ℕ) (c : ℚ) :
    actualAffineChartToField g c
      ((derivative (affine g c)).eval₂ (k (affine g c)) (x (affine g c))) ≠ 0 := by
  intro h
  have hzero := actualAffineChartToField_injective g c
    (h.trans (map_zero (actualAffineChartToField g c)).symm)
  have he := congrArg (affineToReduced g c) hzero
  rw [affine_eval_polynomial,affineToReduced_of,map_zero] at he
  have hp := congrArg QuadraticAlgebra.re he
  change (affine g c).derivative = 0 at hp
  have hdeg : ((2*g+1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show 2*g+1 ≠ 0 by omega)
  change derivative ((X:ℚ[X])^(2*g+1)+C c) = 0 at hp
  rw [derivative_add,derivative_C,add_zero,derivative_X_pow,
    mul_eq_zero] at hp
  rcases hp with hp | hp
  · exact hdeg (by simpa only [← Polynomial.C_eq_natCast, Polynomial.C_eq_zero] using hp)
  · exact (pow_ne_zero _ X_ne_zero) hp
end DotFaltInfinityField
end

-- FaltActualAntidiagonalAffineProduct
section
namespace DotFaltActualAntidiagonal
open Polynomial DotFaltOverlap DotFaltInfinityField DotFaltActualInfinityJet
open scoped TensorProduct
abbrev AffineProduct (g : ℕ) (c : ℚ) := A (affine g c) ⊗[ℚ] A (affine g c)
noncomputable def affinePairLeft (g : ℕ) (c : ℚ) :
    A (affine g c) →+* AffineProduct g c :=
  (Algebra.TensorProduct.includeLeft : A (affine g c) →ₐ[ℚ] AffineProduct g c).toRingHom
noncomputable def affinePairRight (g : ℕ) (c : ℚ) :
    A (affine g c) →+* AffineProduct g c :=
  (Algebra.TensorProduct.includeRight : A (affine g c) →ₐ[ℚ] AffineProduct g c).toRingHom
noncomputable def affineAntidiagonalIdeal (g : ℕ) (c : ℚ) : Ideal (AffineProduct g c) :=
  Ideal.span {affinePairRight g c (x (affine g c)) - affinePairLeft g c (x (affine g c)),
    affinePairRight g c (y (affine g c)) + affinePairLeft g c (y (affine g c))}
private theorem affinePair_constant (g : ℕ) (c b : ℚ) :
    affinePairRight g c (k (affine g c) b) = affinePairLeft g c (k (affine g c) b) := by
  have hR := (Algebra.TensorProduct.includeRight : A (affine g c) →ₐ[ℚ]
    AffineProduct g c).commutes b
  have hL := (Algebra.TensorProduct.includeLeft : A (affine g c) →ₐ[ℚ]
    AffineProduct g c).commutes b
  exact hR.trans hL.symm
private theorem actual_lower_kernel_affine_row_zero
    (g m : ℕ) (c : ℚ) {ι : Type*}
    (i j r s : ι → ℕ) (α : actualLowerKernels (2*g+1) m c i j r s m)
    (n : ℕ) (hn : n < m) :
    (finiteAffineNumerator (2*g+1) m (x (affine g c)) (y (affine g c))
      α.val.support (fun a => k (affine g c) (α.val a)) i j r s).coeff n = 0 := by
  let P := affine g c
  let E := actualAffineChartToField g c
  have hx : E (x P) = (curveU g c)⁻¹ := by
    change affineToInfinityField g c (affineToReduced g c (x (affine g c))) = _
    rw [affineToReduced_X,affineToInfinityField_X] <;> rfl
  have hy : E (y P) = curveY g c := by
    change affineToInfinityField g c (affineToReduced g c (y (affine g c))) = _
    rw [affineToReduced_Y,affineToInfinityField_Y]
  have hC (a : ℚ) : E (k P a) = curveScalars g c (C a) := by
    change affineToInfinityField g c
      (affineToReduced g c (AdjoinRoot.of (X^2-C (affine g c)) (C a))) = _
    rw [affineToReduced_of,affineToInfinityField_C]
  have hvan := actualLowerKernels_exact_vanishing g m c i j r s α
  let T := α.val.support
  let a₀ := fun a => k P (α.val a)
  let N := finiteAffineNumerator (2*g+1) m (x P) (y P) T a₀ i j r s
  have hcoeff := finiteAffineNumerator_coeff_map E (2*g+1) m n (x P) (y P) hn.le T a₀ i j r s
  have hof : (PowerSeries.coeff n)
        (actualAffineNumeratorAtReciprocalField α.val.support g c (fun a => α.val a) i j r s) = 0 :=
    (PowerSeries.X_pow_dvd_iff.mp hvan) n hn
  have hzero : E (N.coeff n) = 0 := by
    change E (N.coeff n) = 0
    rw [show E (N.coeff n) = _ from hcoeff]
    simpa only [a₀,T,hC,hx,hy,actualAffineNumeratorAtReciprocalField] using hof
  exact (actualAffineChartToField_injective g c) (hzero.trans (map_zero E).symm)
set_option maxHeartbeats 700000 in
theorem actual_lower_kernel_global_antidiagonal
    (g m : ℕ) (c : ℚ) (hc : c ≠ 0) {ι : Type*}
    (i j r s : ι → ℕ) (α : actualLowerKernels (2*g+1) m c i j r s m) :
    let P := affine g c
    let L := affinePairLeft g c
    let D := affinePairRight g c
    (∑ a ∈ α.val.support, L (k P (α.val a)) * (L (x P))^(i a) * (L (y P))^(j a) *
      (D (x P))^(r a) * (D (y P))^(s a)) ∈ (affineAntidiagonalIdeal g c)^m := by
  intro P L D
  let E := actualAffineChartToField g c
  have h₂ : (D (y P))^2 = (D (x P))^(2*g+1)+L (k P c) := by
    have h := congrArg D (relation P)
    change D ((y P)^2) = D ((X^(2*g+1)+C c).eval₂ (k P) (x P)) at h
    rw [eval₂_add,eval₂_pow,eval₂_X,eval₂_C,map_add,map_pow,map_pow] at h
    have hc' : D (k P c) = L (k P c) := affinePair_constant g c c
    rw [hc'] at h
    exact h
  have hxI : D (x P) - L (x P) ∈ affineAntidiagonalIdeal g c :=
    Ideal.subset_span (by simp [P,L,D])
  have hyI : D (y P) + L (y P) ∈ affineAntidiagonalIdeal g c :=
    Ideal.subset_span (by simp [P,L,D])
  exact actual_numerator_mem_antidiagonal_ideal_power g m c hc E
    (actualAffineChartToField_injective g c) (actualAffineChartToField_y_nonzero g c)
    (actualAffineChartToField_J_nonzero g c)
    L (affineAntidiagonalIdeal g c) (D (x P)) (D (y P)) hxI hyI h₂
    α.val.support (fun a => k P (α.val a)) i j r s (actual_lower_kernel_affine_row_zero g m c i j r s α)
end DotFaltActualAntidiagonal
end

-- FaltActualTensorJet
section
namespace DotFaltActualTensorJet
open DotFaltAffineCatalan DotFaltOverlap DotFaltActualAntidiagonal
open scoped TensorProduct
abbrev Chart (g : ℕ) (c : ℚ) := Coord (2*g+1) c
private def includeLQ {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] : A →ₐ[ℚ] A ⊗[ℚ] B where
  toRingHom := Algebra.TensorProduct.includeLeftRingHom
  commutes' r := rfl
noncomputable def liftQ {A B S : Type*} [CommRing A] [CommRing B] [CommRing S]
    [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ S] (f : A →ₐ[ℚ] S) (g : B →ₐ[ℚ] S) :
    A ⊗[ℚ] B →ₐ[ℚ] S := by
  letI : SMulCommClass ℚ ℚ A := ⟨fun r s a => by rw [smul_smul,smul_smul,mul_comm r s]⟩
  exact Algebra.TensorProduct.lift (R := ℚ) (S := ℚ) f g (fun x y => mul_comm (f x) (g y))
theorem liftQ_tmul {A B S : Type*} [CommRing A] [CommRing B] [CommRing S]
    [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ S] (f : A →ₐ[ℚ] S) (g : B →ₐ[ℚ] S)
    (a : A) (b : B) :
    liftQ f g (a ⊗ₜ[ℚ] b) = f a * g b := rfl
noncomputable def jetFactor (g : ℕ) (c : ℚ)
    (incl : Chart g c →ₐ[ℚ] AffineProduct g c) :
    Chart g c →ₐ[ℚ] PowerSeries (AffineProduct g c) where
  toRingHom := (PowerSeries.map incl.toRingHom).comp (chartHom (2*g+1) c)
  commutes' r := by
    let P := equation (2*g+1) c
    change PowerSeries.map incl.toRingHom (chartHom (2*g+1) c (k P r)) =
      algebraMap ℚ (PowerSeries (AffineProduct g c)) r
    rw [PowerSeries.algebraMap_apply,chartHom,mapChart_k,RingHom.comp_apply,PowerSeries.map_C]
    exact congrArg PowerSeries.C (incl.commutes r)
noncomputable def constantFactor (g : ℕ) (c : ℚ)
    (incl : Chart g c →ₐ[ℚ] AffineProduct g c) :
    Chart g c →ₐ[ℚ] PowerSeries (AffineProduct g c) where
  toRingHom := PowerSeries.C.comp incl.toRingHom
  commutes' r := by
    change PowerSeries.C (incl (algebraMap ℚ (Chart g c) r)) =
      algebraMap ℚ (PowerSeries (AffineProduct g c)) r
    rw [incl.commutes, PowerSeries.algebraMap_apply]
noncomputable def leftJet (g : ℕ) (c : ℚ) :
    AffineProduct g c →ₐ[ℚ] PowerSeries (AffineProduct g c) :=
  liftQ (jetFactor g c includeLQ)
    (constantFactor g c (Algebra.TensorProduct.includeRight (R := ℚ)))
noncomputable def rightJet (g : ℕ) (c : ℚ) :
    AffineProduct g c →ₐ[ℚ] PowerSeries (AffineProduct g c) :=
  liftQ (constantFactor g c includeLQ)
    (jetFactor g c (Algebra.TensorProduct.includeRight (R := ℚ)))
private theorem constant_jetFactor (g : ℕ) (c : ℚ)
    (incl : Chart g c →ₐ[ℚ] AffineProduct g c) (s : Chart g c) :
    PowerSeries.constantCoeff (jetFactor g c incl s) = incl s := by
  change MvPowerSeries.constantCoeff (MvPowerSeries.map incl.toRingHom
    (chartHom (2*g+1) c s)) = incl s
  rw [MvPowerSeries.constantCoeff_map]
  change incl (PowerSeries.constantCoeff.comp (chartHom (2*g+1) c) s) = incl s
  rw [constant_comp_chartHom, RingHom.id_apply]
private theorem constant_constantFactor (g : ℕ) (c : ℚ)
    (incl : Chart g c →ₐ[ℚ] AffineProduct g c) (s : Chart g c) :
    PowerSeries.constantCoeff (constantFactor g c incl s) = incl s :=
  PowerSeries.constantCoeff_C _
private theorem const_alg_tmul_ext (g : ℕ) (c : ℚ)
    (F : AffineProduct g c →ₐ[ℚ] PowerSeries (AffineProduct g c))
    (h : ∀ a b : Chart g c, PowerSeries.constantCoeff (F (a ⊗ₜ[ℚ] b)) = a ⊗ₜ[ℚ] b)
    (s : AffineProduct g c) : PowerSeries.constantCoeff (F s) = s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact h a b
  | add a b ha hb => simp only [map_add,ha,hb]
theorem constant_leftJet (g : ℕ) (c : ℚ) (s : AffineProduct g c) :
    PowerSeries.constantCoeff (leftJet g c s) = s := by
  apply const_alg_tmul_ext g c
  intro a b
  let inclL : Chart g c →ₐ[ℚ] AffineProduct g c := includeLQ
  let inclR : Chart g c →ₐ[ℚ] AffineProduct g c :=
    Algebra.TensorProduct.includeRight (R := ℚ)
  have H : leftJet g c (a ⊗ₜ[ℚ] b) =
      jetFactor g c inclL a * constantFactor g c inclR b :=
    liftQ_tmul (A := Chart g c) (B := Chart g c) (S := PowerSeries (AffineProduct g c))
      (jetFactor g c inclL) (constantFactor g c inclR) a b
  have htmul : inclL a * inclR b = (a ⊗ₜ[ℚ] b : AffineProduct g c) := by
    let a1 : AffineProduct g c := a ⊗ₜ[ℚ] (1 : Chart g c)
    let b1 : AffineProduct g c := (1 : Chart g c) ⊗ₜ[ℚ] b
    change a1*b1 = _
    have hp := Algebra.TensorProduct.tmul_mul_tmul (R := ℚ)
      a (1 : Chart g c) (1 : Chart g c) b
    exact hp.trans (congrArg₂ (fun (r t : Chart g c) => (r ⊗ₜ[ℚ] t : AffineProduct g c))
      (mul_one a) (one_mul b))
  have hmul := map_mul (PowerSeries.constantCoeff (R := AffineProduct g c))
    (jetFactor g c inclL a) (constantFactor g c inclR b)
  have h12 := congrArg₂ (fun x y : AffineProduct g c => x*y)
    (constant_jetFactor g c inclL a) (constant_constantFactor g c inclR b)
  exact (congrArg (PowerSeries.constantCoeff (R := AffineProduct g c)) H).trans
    (hmul.trans (h12.trans htmul))
theorem constant_rightJet (g : ℕ) (c : ℚ) (s : AffineProduct g c) :
    PowerSeries.constantCoeff (rightJet g c s) = s := by
  apply const_alg_tmul_ext g c
  intro a b
  let inclL : Chart g c →ₐ[ℚ] AffineProduct g c := includeLQ
  let inclR : Chart g c →ₐ[ℚ] AffineProduct g c :=
    Algebra.TensorProduct.includeRight (R := ℚ)
  have H : rightJet g c (a ⊗ₜ[ℚ] b) =
      constantFactor g c inclL a * jetFactor g c inclR b :=
    liftQ_tmul (A := Chart g c) (B := Chart g c) (S := PowerSeries (AffineProduct g c))
      (constantFactor g c inclL) (jetFactor g c inclR) a b
  have htmul : inclL a * inclR b = (a ⊗ₜ[ℚ] b : AffineProduct g c) := by
    let a1 : AffineProduct g c := a ⊗ₜ[ℚ] (1 : Chart g c)
    let b1 : AffineProduct g c := (1 : Chart g c) ⊗ₜ[ℚ] b
    change a1*b1 = _
    have hp := Algebra.TensorProduct.tmul_mul_tmul (R := ℚ)
      a (1 : Chart g c) (1 : Chart g c) b
    exact hp.trans (congrArg₂ (fun (r t : Chart g c) => (r ⊗ₜ[ℚ] t : AffineProduct g c))
      (mul_one a) (one_mul b))
  have hmul := map_mul (PowerSeries.constantCoeff (R := AffineProduct g c))
    (constantFactor g c inclL a) (jetFactor g c inclR b)
  have h12 := congrArg₂ (fun x y : AffineProduct g c => x*y)
    (constant_constantFactor g c inclL a) (constant_jetFactor g c inclR b)
  exact (congrArg (PowerSeries.constantCoeff (R := AffineProduct g c)) H).trans
    (hmul.trans (h12.trans htmul))
theorem actual_mixed_antidiagonal_order (g m i j : ℕ) (c : ℚ) {s : AffineProduct g c}
    (hs : s ∈ (affineAntidiagonalIdeal g c)^m) :
    PowerSeries.coeff j (rightJet g c (PowerSeries.coeff i (leftJet g c s))) ∈
      (affineAntidiagonalIdeal g c)^(m-(i+j)) := by
  let I := affineAntidiagonalIdeal g c
  exact DotFaltJetIdeal.coeff_map_ideal_pow_twice I I I (leftJet g c).toRingHom
    (rightJet g c).toRingHom
    (fun a ha => by change PowerSeries.constantCoeff (leftJet g c a) ∈ I; rwa [constant_leftJet])
    (fun a ha => by change PowerSeries.constantCoeff (rightJet g c a) ∈ I; rwa [constant_rightJet])
    m i j hs
theorem coeff_leftJet_tmul (g : ℕ) (c : ℚ) (a b : Chart g c) (i : ℕ) :
    PowerSeries.coeff i (leftJet g c (a ⊗ₜ[ℚ] b)) =
      (PowerSeries.coeff i (chartHom (2*g+1) c a) ⊗ₜ[ℚ]
        b : AffineProduct g c) := by
  let inclL : Chart g c →ₐ[ℚ] AffineProduct g c := includeLQ
  let inclR : Chart g c →ₐ[ℚ] AffineProduct g c :=
    Algebra.TensorProduct.includeRight (R := ℚ)
  have H : leftJet g c (a ⊗ₜ[ℚ] b) =
      jetFactor g c inclL a * constantFactor g c inclR b :=
    liftQ_tmul (A := Chart g c) (B := Chart g c) (S := PowerSeries (AffineProduct g c))
      (jetFactor g c inclL) (constantFactor g c inclR) a b
  have Hc := congrArg (PowerSeries.coeff (R := AffineProduct g c) i) H
  refine Hc.trans ?_
  change PowerSeries.coeff i (PowerSeries.map inclL.toRingHom (chartHom (2*g+1) c a) * PowerSeries.C (inclR b)) = _
  rw [PowerSeries.coeff_mul_C,PowerSeries.coeff_map]
  let a1 : AffineProduct g c := (PowerSeries.coeff i (chartHom (2*g+1) c a)) ⊗ₜ[ℚ] (1 : Chart g c)
  let b1 : AffineProduct g c := (1 : Chart g c) ⊗ₜ[ℚ] (b)
  change a1*b1 = _
  let ac : Chart g c := PowerSeries.coeff i (chartHom (2*g+1) c a)
  have hp := Algebra.TensorProduct.tmul_mul_tmul (R := ℚ) ac (1 : Chart g c) (1 : Chart g c) b
  exact hp.trans (congrArg₂ (fun (r t : Chart g c) => (r ⊗ₜ[ℚ] t : AffineProduct g c))
    (mul_one ac) (one_mul b))
theorem coeff_rightJet_tmul (g : ℕ) (c : ℚ) (a b : Chart g c) (i : ℕ) :
    PowerSeries.coeff i (rightJet g c (a ⊗ₜ[ℚ] b)) =
      (a ⊗ₜ[ℚ]
        PowerSeries.coeff i (chartHom (2*g+1) c b) : AffineProduct g c) := by
  let inclL : Chart g c →ₐ[ℚ] AffineProduct g c := includeLQ
  let inclR : Chart g c →ₐ[ℚ] AffineProduct g c :=
    Algebra.TensorProduct.includeRight (R := ℚ)
  have H : rightJet g c (a ⊗ₜ[ℚ] b) =
      constantFactor g c inclL a * jetFactor g c inclR b :=
    liftQ_tmul (A := Chart g c) (B := Chart g c) (S := PowerSeries (AffineProduct g c))
      (constantFactor g c inclL) (jetFactor g c inclR) a b
  have Hc := congrArg (PowerSeries.coeff (R := AffineProduct g c) i) H
  refine Hc.trans ?_
  change PowerSeries.coeff i (PowerSeries.C (inclL a) * PowerSeries.map inclR.toRingHom (chartHom (2*g+1) c b)) = _
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_map]
  let a1 : AffineProduct g c := (a) ⊗ₜ[ℚ] (1 : Chart g c)
  let b1 : AffineProduct g c := (1 : Chart g c) ⊗ₜ[ℚ] (PowerSeries.coeff i (chartHom (2*g+1) c b))
  change a1*b1 = _
  let bc : Chart g c := PowerSeries.coeff i (chartHom (2*g+1) c b)
  have hp := Algebra.TensorProduct.tmul_mul_tmul (R := ℚ) a (1 : Chart g c) (1 : Chart g c) bc
  exact hp.trans (congrArg₂ (fun (r t : Chart g c) => (r ⊗ₜ[ℚ] t : AffineProduct g c))
    (mul_one a) (one_mul bc))
theorem eval_mixed_tmul (g : ℕ) (c : ℚ) (a b : Chart g c) (i j : ℕ)
    (evL evR : Chart g c →ₐ[ℚ] ℚ) :
    liftQ evL evR (PowerSeries.coeff j (rightJet g c
      (PowerSeries.coeff i (leftJet g c (a ⊗ₜ[ℚ] b))))) =
      PowerSeries.coeff i (PowerSeries.map evL.toRingHom (chartHom (2*g+1) c a)) *
      PowerSeries.coeff j (PowerSeries.map evR.toRingHom (chartHom (2*g+1) c b)) := by
  let A : Chart g c := PowerSeries.coeff i (chartHom (2*g+1) c a)
  let B : Chart g c := PowerSeries.coeff j (chartHom (2*g+1) c b)
  have hL := coeff_leftJet_tmul g c a b i
  have hR := coeff_rightJet_tmul g c A b j
  have H := congrArg (fun z : AffineProduct g c => PowerSeries.coeff j (rightJet g c z)) hL
  have H' := congrArg (liftQ evL evR) (H.trans hR)
  rw [PowerSeries.coeff_map,PowerSeries.coeff_map]
  exact H'.trans (liftQ_tmul evL evR A B)
end DotFaltActualTensorJet
end

-- FaltTrimOneWitness
section
namespace DotFaltOneWitness
theorem angle_of_one_witness {g a b d d1 d2 i1 i2 eta gamma C4 C17 C1 P : ℝ}
    (hg : 0 < g) (ha : 0 < a) (hab : a ≤ b) (hd : 0 < d)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (heta : 0 ≤ eta)
    (h4 : 0 ≤ C4) (h17 : 0 ≤ C17) (h1 : 0 ≤ C1) (hgamma : 0 < gamma)
    (hi1 : i1 ≤ eta*d1) (hi2 : i2 ≤ eta*d2) (hd21 : d2 ≤ d1)
    (hbalanced : d1*a^2 + d2*b^2 ≤ (23/16)*g*(d*a*b))
    (hbudget : C4*eta + C1/a + C17*(1+2*eta+1/gamma)/a^2 ≤ 1/(46*g))
    (hmain : -C4*(i1*a^2+i2*b^2)-C17*(d1+i1+i2)-C17*d1/gamma ≤
      d1/(2*g)*a^2 + d2/(2*g)*b^2 - d*P + C1*(d1*a+d2*b)) :
    P ≤ (3/4)*a*b := by
  have hb := ha.trans_le hab
  let S := d1*a^2+d2*b^2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hscale : 0 ≤ d*a*b := by positivity
  have hC : C4*(i1*a^2+i2*b^2) ≤ C4*eta*S := by
    have hh := add_le_add
      (mul_le_mul_of_nonneg_right hi1 (sq_nonneg a))
      (mul_le_mul_of_nonneg_right hi2 (sq_nonneg b))
    dsimp [S]
    calc
      _ ≤ C4*(eta*d1*a^2+eta*d2*b^2) := mul_le_mul_of_nonneg_left hh h4
      _ = _ := by ring
  have hlinear : C1*(d1*a+d2*b) ≤ (C1/a)*S := by
    have hbb : a*b ≤ b^2 := by nlinarith [mul_le_mul_of_nonneg_right hab hb.le]
    have hh : (d1*a+d2*b)*a ≤ S := by
      dsimp [S]
      nlinarith [mul_le_mul_of_nonneg_left hbb hd2]
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left hh h1]
  have hbase : d1*a^2 ≤ S := by dsimp [S]; nlinarith [mul_nonneg hd2 (sq_nonneg b)]
  have hcoef : 0 ≤ C17*(1+2*eta+1/gamma) := by positivity
  have hconst : C17*(d1+i1+i2)+C17*d1/gamma ≤ (C17*(1+2*eta+1/gamma)/a^2)*S := by
    have hid : i2 ≤ eta*d1 := hi2.trans (mul_le_mul_of_nonneg_left hd21 heta)
    have hmul : C17*(d1+i1+i2)+C17*d1/gamma ≤ C17*(1+2*eta+1/gamma)*d1 := by
      have hidx : d1+i1+i2 ≤ (1+2*eta)*d1 := by linarith only [hi1, hid]
      calc
        _ ≤ C17*((1+2*eta)*d1)+C17*d1/gamma :=
          by linarith only [mul_le_mul_of_nonneg_left hidx h17]
        _ = _ := by ring
    refine hmul.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha)]
    calc
      _ = C17*(1+2*eta+1/gamma)*(d1*a^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbase hcoef
  have hleading : d1/(2*g)*a^2+d2/(2*g)*b^2 ≤ (23/32)*(d*a*b) := by
    have hSg : S/(2*g) ≤ (23/32)*(d*a*b) := by
      rw [div_le_iff₀ (by positivity : 0 < 2*g)]
      dsimp [S]
      nlinarith only [hbalanced]
    convert hSg using 1 <;> dsimp [S] <;> ring
  have hinter : (1/(46*g))*S ≤ (1/32)*(d*a*b) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 46*g)]
    dsimp [S]
    nlinarith only [hbalanced]
  have hrem : C4*(i1*a^2+i2*b^2) + C1*(d1*a+d2*b) +
      (C17*(d1+i1+i2)+C17*d1/gamma) ≤ (1/32)*(d*a*b) := by
    calc
      _ ≤ (C4*eta+C1/a+C17*(1+2*eta+1/gamma)/a^2)*S := by
        rw [add_mul, add_mul]
        exact add_le_add (add_le_add hC hlinear) hconst
      _ ≤ (1/(46*g))*S := mul_le_mul_of_nonneg_right hbudget hS
      _ ≤ _ := hinter
  have hgoal : d*P ≤ d*((3/4)*a*b) := by linarith only [hmain, hleading, hrem]
  by_contra! hbad
  exact (not_lt_of_ge hgoal) (mul_lt_mul_of_pos_left hbad hd)
theorem balanced_of_rounded_parameters {g N a b D d d1 d2 : ℝ}
    (hg : 2 ≤ g) (ha : 0 < a) (hab : a ≤ b)
    (hD : 0 ≤ D) (hscale : 128*N*a^2 ≤ g*D)
    (hd : D/(a*b) ≤ d)
    (hd1 : d1 ≤ Real.sqrt (g+1/32)*D/a^2 + N)
    (hd2 : d2 ≤ Real.sqrt (g+1/32)*D/b^2) :
    d1*a^2+d2*b^2 ≤ (23/16)*g*(d*a*b) := by
  have hg0 : 0 < g := by linarith
  have hb := ha.trans_le hab
  have hs : Real.sqrt (g+1/32) ≤ (183/256)*g := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg (g+1/32)) (by positivity : 0 ≤ (183/256 : ℝ)*g),
      Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) hg0.le]
  have hA := mul_le_mul_of_nonneg_right hd1 (sq_nonneg a)
  have hB := mul_le_mul_of_nonneg_right hd2 (sq_nonneg b)
  have eA : (Real.sqrt (g+1/32)*D/a^2+N)*a^2 =
      Real.sqrt (g+1/32)*D+N*a^2 := by field_simp
  have eB : (Real.sqrt (g+1/32)*D/b^2)*b^2 = Real.sqrt (g+1/32)*D := by
    field_simp
  rw [eA] at hA
  rw [eB] at hB
  have hD' : D ≤ d*a*b := by
    have h := (div_le_iff₀ (mul_pos ha hb)).mp hd
    nlinarith only [h]
  have hmult := mul_le_mul_of_nonneg_left hD' (by positivity : 0 ≤ (23/16 : ℝ)*g)
  nlinarith only [hscale, hA, hB, mul_le_mul_of_nonneg_right hs hD, hmult]
theorem two_quadratic_sign_product {R : Type*} [CommRing R]
    (A B C E u v f h : R) (hf : u^2=f) (hh : v^2=h) :
    (A+B*u+C*v+E*u*v)*(A+B*u-C*v-E*u*v)*
      (A-B*u+C*v-E*u*v)*(A-B*u-C*v+E*u*v) =
        (A^2+B^2*f-h*(C^2+E^2*f))^2-4*f*(A*B-h*C*E)^2 := by
  rw [← hf, ← hh]
  ring
end DotFaltOneWitness
end

-- FaltTrimNormDegree
section
namespace DotFaltNormDegree
def quartic {R : Type*} [CommRing R] (f h A B C E : R) : R :=
  (A^2+B^2*f-h*(C^2+E^2*f))^2-4*f*(A*B-h*C*E)^2
theorem quartic_scale {R : Type*} [CommRing R] (f h A B C E q : R) :
    quartic f h (q*A) (q*B) (q*C) (q*E) = q^4 * quartic f h A B C E := by
  unfold quartic
  ring
theorem map_quartic {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f h A B C E : R) :
    φ (quartic f h A B C E) = quartic (φ f) (φ h) (φ A) (φ B) (φ C) (φ E) := by
  have h4 : φ (4:R) = (4:S) := map_natCast φ 4
  simp [quartic, h4]
theorem clear_quartic {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f h A B C E : R) (a b c e q : S)
    (hA : φ A = q*a) (hB : φ B = q*b) (hC : φ C = q*c) (hE : φ E = q*e) :
    φ (quartic f h A B C E) = q^4 * quartic (φ f) (φ h) a b c e := by
  rw [map_quartic, hA, hB, hC, hE, quartic_scale]
theorem clear_quartic_nonzero {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (φ : R →+* S) (f h A B C E : R) (a b c e q : S)
    (hA : φ A = q*a) (hB : φ B = q*b) (hC : φ C = q*c) (hE : φ E = q*e)
    (hq : q ≠ 0) (hnorm : quartic (φ f) (φ h) a b c e ≠ 0) :
    quartic f h A B C E ≠ 0 := by
  intro hzero
  have hh := clear_quartic φ f h A B C E a b c e q hA hB hC hE
  rw [hzero, map_zero] at hh
  exact (mul_ne_zero (pow_ne_zero _ hq) hnorm) hh.symm
open MvPolynomial
theorem quartic_degreeOf {R ι : Type*} [CommRing R] (i : ι)
    (f h A B C E : MvPolynomial ι R) (m : ℕ)
    (hA : 2*degreeOf i A ≤ m)
    (hB : 2*degreeOf i B + degreeOf i f ≤ m)
    (hC : 2*degreeOf i C + degreeOf i h ≤ m)
    (hE : 2*degreeOf i E + degreeOf i f + degreeOf i h ≤ m) :
    degreeOf i (quartic f h A B C E) ≤ 2*m := by
  have addB (u v : MvPolynomial ι R) (k : ℕ)
      (hu : degreeOf i u ≤ k) (hv : degreeOf i v ≤ k) :
      degreeOf i (u+v) ≤ k :=
    (degreeOf_add_le i u v).trans (max_le hu hv)
  have subB (u v : MvPolynomial ι R) (k : ℕ)
      (hu : degreeOf i u ≤ k) (hv : degreeOf i v ≤ k) :
      degreeOf i (u-v) ≤ k :=
    (degreeOf_sub_le i u v).trans (max_le hu hv)
  have HA := degreeOf_pow_le i A 2
  have HB := degreeOf_pow_le i B 2
  have HC := degreeOf_pow_le i C 2
  have HE := degreeOf_pow_le i E 2
  have htop : degreeOf i (A^2+B^2*f) ≤ m := by
    apply addB
    · omega
    · have hh := degreeOf_mul_le i (B^2) f
      omega
  have hbot : degreeOf i (C^2+E^2*f) ≤ m-degreeOf i h := by
    apply addB
    · omega
    · have hh := degreeOf_mul_le i (E^2) f
      omega
  have hp : degreeOf i (A^2+B^2*f-h*(C^2+E^2*f)) ≤ m := by
    apply subB _ _ _ htop
    have hh := degreeOf_mul_le i h (C^2+E^2*f)
    omega
  have hAB := degreeOf_mul_le i A B
  have hCE := degreeOf_mul_le i C E
  have hhCE := degreeOf_mul_le i h (C*E)
  have hzero : degreeOf i (4 : MvPolynomial ι R) = 0 := by
    rw [show (4 : MvPolynomial ι R) = MvPolynomial.C (4 : R) from (map_natCast (MvPolynomial.C : R →+* MvPolynomial ι R) 4).symm, degreeOf_C]
  have hmul := degreeOf_mul_le i (4 : MvPolynomial ι R) f
  have hsquare := degreeOf_pow_le i (A*B-h*C*E) 2
  have hwhole := degreeOf_mul_le i (4*f) ((A*B-h*C*E)^2)
  have hsharp : 2*degreeOf i (A*B-h*C*E)+degreeOf i f ≤ 2*m := by
    rw [mul_assoc h C E]
    have hh := degreeOf_sub_le i (A*B) (h*(C*E))
    rcases le_total (degreeOf i (A*B)) (degreeOf i (h*(C*E))) with H | H
    · rw [max_eq_right H] at hh
      omega
    · rw [max_eq_left H] at hh
      omega
  unfold quartic
  apply subB
  · have hh := degreeOf_pow_le i (A^2+B^2*f-h*(C^2+E^2*f)) 2
    omega
  · omega
end DotFaltNormDegree
end

-- FaltTrimRothBranchCore
section
namespace DotFaltRothBranchTransfer
open MvPowerSeries DotFaltNormDegree
variable {ι R : Type*} [CommRing R]
theorem split_coeff {p q : MvPowerSeries ι R} {n : ι →₀ ℕ}
    (hn : coeff n (p*q) ≠ 0) :
    ∃ i j : ι →₀ ℕ, i+j=n ∧ coeff i p ≠ 0 ∧ coeff j q ≠ 0 := by
  classical
  by_contra h
  apply hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have he := Finset.mem_antidiagonal.mp hij
  by_cases h1 : coeff ij.1 p = 0
  · simp [h1]
  · by_cases h2 : coeff ij.2 q = 0
    · simp [h2]
    · exact (h ⟨ij.1,ij.2,he,h1,h2⟩).elim
theorem split_four {p q r s : MvPowerSeries ι R} {n : ι →₀ ℕ}
    (hn : coeff n (p*q*r*s) ≠ 0) :
    ∃ i j k l : ι →₀ ℕ, i+j+k+l=n ∧
      coeff i p ≠ 0 ∧ coeff j q ≠ 0 ∧ coeff k r ≠ 0 ∧ coeff l s ≠ 0 := by
  obtain ⟨a,l,hal,ha,hl⟩ := split_coeff hn
  obtain ⟨b,k,hbk,hb,hk⟩ := split_coeff ha
  obtain ⟨i,j,hij,hi,hj⟩ := split_coeff hb
  exact ⟨i,j,k,l,by rw [hij,hbk,hal],hi,hj,hk,hl⟩
theorem factor_coeff_le {p q : MvPowerSeries ι R} {n : ι →₀ ℕ}
    (hn : coeff n (p*q) ≠ 0) :
    ∃ i ≤ n, coeff i p ≠ 0 := by
  obtain ⟨i,j,hij,hi,_⟩ := split_coeff hn
  refine ⟨i,?_,hi⟩
  intro t
  have h := congrArg (fun k : ι →₀ ℕ => k t) hij
  simp only [Finsupp.add_apply] at h
  omega
theorem normalized_index {i n : Fin 2 →₀ ℕ} (hi : i ≤ n)
    {r1 r2 eps : ℝ} (h1 : 0 < r1) (h2 : 0 < r2)
    (hn : (n 0 : ℝ)/r1 + (n 1 : ℝ)/r2 ≤ 4*eps) :
    (i 0 : ℝ)/r1 + (i 1 : ℝ)/r2 ≤ 4*eps := by
  have h0 : (i 0 : ℝ) ≤ (n 0 : ℝ) := by exact_mod_cast hi 0
  have h1' : (i 1 : ℝ) ≤ (n 1 : ℝ) := by exact_mod_cast hi 1
  exact (add_le_add (div_le_div_of_nonneg_right h0 h1.le)
    (div_le_div_of_nonneg_right h1' h2.le)).trans hn
end DotFaltRothBranchTransfer
end

-- FaltTrimRothBranchTransfer
section
namespace DotFaltRothBranchTransfer
open MvPowerSeries DotFaltNormDegree
variable {ι R : Type*} [CommRing R]
private theorem five_factor_coeff_le {p q r s g : MvPowerSeries ι R} {n : ι →₀ ℕ}
    (hn : coeff n (p*q*r*s*g) ≠ 0) : ∃ i ≤ n, coeff i p ≠ 0 := by
  rw [mul_assoc (p*q*r) s g, mul_assoc (p*q) r (s*g), mul_assoc p q (r*(s*g))] at hn
  exact factor_coeff_le (p := p) (q := q*(r*(s*g))) (n := n) hn
theorem norm_branch_coeff_le
    (A B C E u v f h g : MvPowerSeries ι R) (hf : u^2=f) (hh : v^2=h)
    {n : ι →₀ ℕ} (hn : coeff n (quartic f h A B C E * g) ≠ 0) :
    ∃ i ≤ n, coeff i (A+B*u+C*v+E*u*v) ≠ 0 := by
  let p := A+B*u+C*v+E*u*v
  let q := A+B*u-C*v-E*u*v
  let r := A-B*u+C*v-E*u*v
  let s := A-B*u-C*v+E*u*v
  have hs : p*q*r*s = quartic f h A B C E :=
    DotFaltOneWitness.two_quadratic_sign_product A B C E u v f h hf hh
  have hcoef : coeff n (p*q*r*s*g) ≠ 0 := by
    rw [hs]
    exact hn
  exact five_factor_coeff_le (p := p) (q := q) (r := r) (s := s) (g := g) (n := n) hcoef
theorem translated_norm_branch
    (a : ι → R) (A B C E f h : MvPolynomial ι R) (u v : MvPowerSeries ι R)
    {n : ι →₀ ℕ} :
    let τ := (MvPolynomial.aeval fun i => MvPolynomial.C (a i) + MvPolynomial.X i).toRingHom
    let φ := MvPolynomial.coeToMvPowerSeries.ringHom.comp τ
    u^2 = φ f → v^2 = φ h →
    (τ (quartic f h A B C E)).coeff n ≠ 0 →
    ∃ i ≤ n, coeff i (φ A+φ B*u+φ C*v+φ E*u*v) ≠ 0 := by
  intro τ φ hfu hhv hn
  apply norm_branch_coeff_le (φ A) (φ B) (φ C) (φ E) u v (φ f) (φ h) 1 hfu hhv
  rw [mul_one, ← map_quartic φ]
  exact hn
end DotFaltRothBranchTransfer
end

-- FaltTrimRothActualRoot
section
namespace DotFaltRothActualRoot
open MvPowerSeries
theorem exists_local_sqrt {ι K : Type*} [Field K] [CharZero K]
    (p : MvPowerSeries ι K) (b : K) (hb : b ≠ 0)
    (hp : constantCoeff p = b^2) :
    ∃ u : MvPowerSeries ι K, u^2=p ∧ constantCoeff u=b := by
  let q : MvPowerSeries ι K := C ((4*b^2)⁻¹)*(p-C b^2)
  have hq : constantCoeff q = 0 := by
    simp [q, hp, map_pow]
  have hs : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero hq
  let F := PowerSeries.substAlgHom (R := K) hs
  let u : MvPowerSeries ι K := C b * F DotFaltAuxiliarySection.signedCatalanRoot
  have hφ : F DotFaltAuxiliarySection.signedCatalanRoot ^ 2 = 1+4*q := by
    have hh := congrArg F (DotFaltAuxiliarySection.signedCatalanRoot_sq (R := K))
    have h4 : PowerSeries.substAlgHom hs (4 : PowerSeries K) = (4 : MvPowerSeries ι K) :=
      map_natCast (PowerSeries.substAlgHom hs) 4
    simpa [F, PowerSeries.substAlgHom_X, h4] using hh
  refine ⟨u,?_,?_⟩
  · have hi : 4 * (C b : MvPowerSeries ι K)^2 * C ((4*b^2)⁻¹) = 1 := by
      have hn : (4:K)*b^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)
      calc
        _ = C ((4*b^2)*(4*b^2)⁻¹) := by simp only [map_mul, map_pow, map_ofNat]
        _ = _ := by rw [mul_inv_cancel₀ hn, map_one]
    dsimp [u]
    rw [mul_pow,hφ]
    dsimp [q]
    linear_combination (p-(C b : MvPowerSeries ι K)^2)*hi
  · have hcr : constantCoeff (F DotFaltAuxiliarySection.signedCatalanRoot) = 1 := by
      change constantCoeff (PowerSeries.substAlgHom hs
        (DotFaltAuxiliarySection.signedCatalanRoot : PowerSeries K)) = 1
      rw [PowerSeries.coe_substAlgHom hs, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hq]
      simpa using (DotFaltAuxiliarySection.coeff_signedCatalanRoot_zero (R := K))
    simp [u, hcr]
theorem constantCoeff_translate {ι K : Type*} [Field K] (a : ι → K)
    (p : MvPolynomial ι K) :
    let τ := (MvPolynomial.aeval fun i => MvPolynomial.C (a i) + MvPolynomial.X i).toRingHom
    let φ := MvPolynomial.coeToMvPowerSeries.ringHom.comp τ
    constantCoeff (φ p) = MvPolynomial.eval a p := by
  classical
  intro τ φ
  have hh : (constantCoeff (σ := ι) (R := K)).comp φ = MvPolynomial.eval₂Hom (RingHom.id K) a := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ,τ]
    · intro i
      simp [φ,τ]
  exact DFunLike.congr_fun hh p
theorem translated_norm_actual_branch {ι K : Type*} [Field K] [CharZero K]
    (a : ι → K) (A B C E f h : MvPolynomial ι K) (b1 b2 : K)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0)
    (hf : MvPolynomial.eval a f = b1^2) (hh : MvPolynomial.eval a h = b2^2)
    {n : ι →₀ ℕ} :
    let τ := (MvPolynomial.aeval fun i => MvPolynomial.C (a i) + MvPolynomial.X i).toRingHom
    let φ := MvPolynomial.coeToMvPowerSeries.ringHom.comp τ
    (τ (DotFaltNormDegree.quartic f h A B C E)).coeff n ≠ 0 →
    ∃ u v : MvPowerSeries ι K,
      u^2=φ f ∧ v^2=φ h ∧ constantCoeff u=b1 ∧ constantCoeff v=b2 ∧
      ∃ i ≤ n, coeff i (φ A+φ B*u+φ C*v+φ E*u*v) ≠ 0 := by
  intro τ φ hn
  obtain ⟨u,hu,huc⟩ := exists_local_sqrt (φ f) b1 hb1 ((constantCoeff_translate a f).trans hf)
  obtain ⟨v,hv,hvc⟩ := exists_local_sqrt (φ h) b2 hb2 ((constantCoeff_translate a h).trans hh)
  exact ⟨u,v,hu,hv,huc,hvc,DotFaltRothBranchTransfer.translated_norm_branch a A B C E f h u v hu hv hn⟩
end DotFaltRothActualRoot
end
