import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk037

-- FaltInfinityReplacementAvoidance
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped nonZeroDivisors BigOperators
namespace DotFaltMumford
open DotFaltAffineIntegral
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem abscissa_shift_bad_parameters_finite (v : (HeightOneSpectrum (CurveAffineIntegers g c))) :
    {a : ℚ | actualXMove g c a∈v.asIdeal}.Finite := by
  letI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  letI : Field ((CurveAffineIntegers g c) ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let φ : ℚ[X] →ₐ[ℚ] ((CurveAffineIntegers g c) ⧸ v.asIdeal) :=
    (Ideal.Quotient.mkₐ ℚ v.asIdeal).comp (IsScalarTower.toAlgHom ℚ ℚ[X] (CurveAffineIntegers g c))
  have he (a : ℚ) : actualXMove g c a∈v.asIdeal ↔ φ X=algebraMap ℚ ((CurveAffineIntegers g c) ⧸ v.asIdeal) a := by
    rw [←Ideal.Quotient.eq_zero_iff_mem]
    change φ (X-C a)=0 ↔ _
    rw [map_sub,sub_eq_zero]
    rw [show φ (C a)=algebraMap ℚ ((CurveAffineIntegers g c) ⧸ v.asIdeal) a from φ.commutes a]
  by_cases h : ∃ a : ℚ,actualXMove g c a∈v.asIdeal
  · obtain ⟨a,ha⟩ := h
    apply (Set.finite_singleton a).subset
    intro b hb
    exact Set.mem_singleton_iff.mpr ((algebraMap ℚ ((CurveAffineIntegers g c) ⧸ v.asIdeal)).injective
      (((he b).mp hb).symm.trans ((he a).mp ha)))
  · have hE : {a : ℚ | actualXMove g c a∈v.asIdeal}=∅ := by
      ext a
      exact iff_false_intro (fun ha => h ⟨a,ha⟩)
    simp [hE]
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem exists_infinity_move_parameters_off_actual_support (T : Finset (HeightOneSpectrum (CurveAffineIntegers g c))) :
    ∃ a b : ℚ, (∀ v∈T,actualXMove g c a∉v.asIdeal) ∧ (∀ v∈T,actualYMove g c b∉v.asIdeal) := by
  classical
  let S := ⋃ v∈(↑T : Set (HeightOneSpectrum (CurveAffineIntegers g c))), {a : ℚ | actualXMove g c a∈v.asIdeal}
  have hS : S.Finite := T.finite_toSet.biUnion (fun v _ => abscissa_shift_bad_parameters_finite g c v)
  obtain ⟨a,ha⟩ := Finset.exists_notMem hS.toFinset
  obtain ⟨b,hb,_,_⟩ := exists_common_shift_avoiding_actual_primes g c T 1 0 1 0
    (Or.inl one_ne_zero) (Or.inl one_ne_zero)
  have hY : actualYMove g c b=yA (2*g+1) c-algebraMap ℚ (CurveAffineIntegers g c) b := by
    unfold actualYMove
    rw [map_neg,IsScalarTower.algebraMap_apply ℚ ℚ[X] (CurveAffineIntegers g c),Polynomial.algebraMap_eq]
    ring
  exact ⟨a,b,fun v hv h => ha (hS.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hv,h⟩⟩)),
    fun v hv => hY.symm ▸ hb v hv⟩
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_infinity_move_coeff_zero_off (a b : ℚ) (v : (HeightOneSpectrum (CurveAffineIntegers g c)))
    (hx : actualXMove g c a∉v.asIdeal) (hy : actualYMove g c b∉v.asIdeal) :
    actualInfinityReplacement g c a b v=0 := by
  have h (z : (CurveAffineIntegers g c)) (hz : z≠0) (hn : z∉v.asIdeal) :
      affineDivisorOfIdeal g c (Ideal.span {z}) v=0 := by
    by_contra h
    have hnI : (Ideal.span ({z} : Set (CurveAffineIntegers g c)))≠⊥ := fun h => hz (Ideal.span_singleton_eq_bot.mp h)
    exact hn (affine_divisor_of_ideal_nonzero_coeff_ideal_le g c _ v hnI h (Ideal.mem_span_singleton_self z))
  unfold actualInfinityReplacement
  rw [Finsupp.sub_apply,Finsupp.smul_apply,h _ (actual_x_move_ne_zero g c a) hx,
    h _ (actual_y_move_ne_zero g c b) hy,smul_zero,sub_zero]
end DotFaltMumford
end

-- FaltBoundedDegreeZeroMoving
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped nonZeroDivisors BigOperators
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 250000 in
def AffineDivisorPresentedBound (D : ActualAffineDivisor g c) (n : ℕ) : Prop :=
  ∃ I J : Ideal (CurveAffineIntegers g c), I≠⊥ ∧ J≠⊥ ∧ actualAffineIdealDegree g c I+actualAffineIdealDegree g c J≤n ∧
    D=affineDivisorOfIdeal g c I-affineDivisorOfIdeal g c J
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_ideal_degree_pow (I : Ideal (CurveAffineIntegers g c)) (hI : I≠⊥) (m : ℕ) :
    actualAffineIdealDegree g c (I^m)=m*actualAffineIdealDegree g c I := by
  induction m with
  | zero => simp only [pow_zero,actualAffineIdealDegree,normalizedFactors_one,Multiset.map_zero,Multiset.sum_zero,Nat.zero_mul]
  | succ m ih =>
    rw [pow_succ,actual_affine_ideal_degree_mul g c _ _ (pow_ne_zero m hI) hI,ih,Nat.succ_mul]
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_divisor_of_ideal_pow (I : Ideal (CurveAffineIntegers g c)) (hI : I≠⊥) (m : ℕ) :
    affineDivisorOfIdeal g c (I^m)=m • affineDivisorOfIdeal g c I := by
  induction m with
  | zero => simp only [pow_zero,affineDivisorOfIdeal,normalizedFactors_one,Multiset.map_zero,Multiset.sum_zero,zero_nsmul]
  | succ m ih =>
    rw [pow_succ,affine_divisor_of_ideal_mul g c _ _ (pow_ne_zero m hI) hI,ih,succ_nsmul]
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_divisor_presented_bound_add (A B : ActualAffineDivisor g c) (n m : ℕ)
    (hA : AffineDivisorPresentedBound g c A n) (hB : AffineDivisorPresentedBound g c B m) :
    AffineDivisorPresentedBound g c (A+B) (n+m) := by
  obtain ⟨I,J,hI,hJ,hDeg,rfl⟩ := hA
  obtain ⟨P,Q,hP,hQ,hDeg',rfl⟩ := hB
  refine ⟨I*P,J*Q,mul_ne_zero hI hP,mul_ne_zero hJ hQ,?_,?_⟩
  · rw [actual_affine_ideal_degree_mul g c _ _ hI hP,actual_affine_ideal_degree_mul g c _ _ hJ hQ]
    omega
  · rw [affine_divisor_of_ideal_mul g c _ _ hI hP,affine_divisor_of_ideal_mul g c _ _ hJ hQ]
    abel
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem bounded_degree_zero_representative_avoiding (T : Finset (HeightOneSpectrum (CurveAffineIntegers g c)))
    (γ : Additive (ClassGroup (CurveAffineIntegers g c))) :
    ∃ D : ActualDegreeZeroAffineDivisor g c,
      AffineDivisorPresentedBound g c D.val (4*(2*g+1)^2) ∧
      affineDivisorClass g c D.val=γ ∧ ∀ v∈T,D.val v=0 := by
  obtain ⟨I,hI,hID,hClass,hTest⟩ := bounded_effective_representative_avoiding g c T γ.toMul
  obtain ⟨a,b,hX,hY⟩ := exists_infinity_move_parameters_off_actual_support g c T
  let e := actualAffineIdealDegree g c I
  let A := affineDivisorOfIdeal g c I
  let Z := actualInfinityReplacement g c a b
  let D := A-e • Z
  have hD : D∈(affineDivisorDegree g c).ker := by
    change affineDivisorDegree g c D=0
    simp [D,A,Z,e,affine_divisor_of_ideal_degree,actual_infinity_replacement_degree_one]
  refine ⟨⟨D,hD⟩,?_,?_,?_⟩
  · let X₀ : Ideal (CurveAffineIntegers g c) := Ideal.span {actualXMove g c a}
    let Y₀ : Ideal (CurveAffineIntegers g c) := Ideal.span {actualYMove g c b}
    have hNX : X₀≠⊥ := fun h => actual_x_move_ne_zero g c a (Ideal.span_singleton_eq_bot.mp h)
    have hNY : Y₀≠⊥ := fun h => actual_y_move_ne_zero g c b (Ideal.span_singleton_eq_bot.mp h)
    refine ⟨I*X₀^(e*g),Y₀^e,mul_ne_zero hI (pow_ne_zero _ hNX),pow_ne_zero _ hNY,?_,?_⟩
    · have hx : actualAffineIdealDegree g c X₀=2 :=
        (affine_degree_span_eq_norm g c _ (actual_x_move_ne_zero g c a)).trans (actual_x_move_norm_degree g c a)
      have hy : actualAffineIdealDegree g c Y₀=2*g+1 :=
        (affine_degree_span_eq_norm g c _ (actual_y_move_ne_zero g c b)).trans (actual_y_move_norm_degree g c b)
      rw [actual_affine_ideal_degree_mul g c _ _ hI (pow_ne_zero _ hNX),
        affine_ideal_degree_pow g c X₀ hNX,affine_ideal_degree_pow g c Y₀ hNY,hx,hy]
      change e+e*g*2+e*(2*g+1)≤_
      calc
        _ = (2*e)*(2*g+1) := by ring
        _ ≤ (2*(2*(2*g+1)))*(2*g+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hID)
        _ = _ := by ring
    · change D=_
      rw [affine_divisor_of_ideal_mul g c _ _ hI (pow_ne_zero _ hNX),
        affine_divisor_of_ideal_pow g c X₀ hNX,affine_divisor_of_ideal_pow g c Y₀ hNY]
      dsimp only [D,Z,actualInfinityReplacement,A,X₀,Y₀]
      rw [nsmul_sub,mul_nsmul,smul_comm e g]
      abel
  · change affineDivisorClass g c D=γ
    simp [D,Z,A,hClass,actual_infinity_replacement_class_zero]
  · intro v hv
    change D v=0
    simp [D,A,Z,hTest v hv,actual_infinity_move_coeff_zero_off g c a b v (hX v hv) (hY v hv)]
end DotFaltMumford
end

-- FaltRelativePrimeNormProduct
section
open scoped BigOperators
namespace DotFaltMumford
noncomputable local instance fractionRingLiftForProofFaltRelativePrimeNormProduct {A K : Type*} [CommRing A] [Field K] [Algebra A K] [FaithfulSMul A K] : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
theorem relNorm_finite_prime_factorization
    {R S I : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [CommRing S] [IsDomain S] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    (s : Finset I) (P : I → Ideal S) (p : I → Ideal R) (e : I → ℕ)
    (hP : ∀ i ∈ s, (P i).IsMaximal)
    (hp : ∀ i ∈ s, (p i).IsMaximal)
    (hlying : ∀ i ∈ s, (P i).LiesOver (p i)) :
    Ideal.relNorm R (∏ i ∈ s, P i ^ e i) =
      ∏ i ∈ s, p i ^ ((P i).inertiaDeg R * e i) := by
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  letI : (P i).IsMaximal := hP i hi
  letI : (p i).IsMaximal := hp i hi
  letI : (P i).LiesOver (p i) := hlying i hi
  rw [map_pow, Ideal.relNorm_eq_pow_of_isMaximal (P i) (p i), pow_mul]
end DotFaltMumford
end

-- FaltPointwiseDescentOrderDraft
section
open scoped BigOperators
namespace DotFaltPointwiseDescent
open DotFaltAuxiliarySection
private theorem secant_self {K : Type*} [CommRing K] (d : ℕ) (u : K) :
    secantSum d u u = (d : K)*u^(d-1) := by
  unfold secantSum
  calc
    _ = ∑ _ ∈ Finset.range d, u^(d-1) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hid := Finset.mem_range.mp hi
      rw [← pow_add, show i+(d-1-i)=d-1 by omega]
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
private theorem map_secant {R K : Type*} [CommRing R] [CommRing K]
    (ε : R →+* K) (d : ℕ) (a b : R) :
    ε (secantSum d a b) = secantSum d (ε a) (ε b) := by
  simp only [secantSum, map_sum, map_mul, map_pow]
theorem cofactor_unit_at_numerator_zero
    {R K : Type*} [CommRing R] [Field K] (ε : R →+* K)
    (d : ℕ) (c u b t : R)
    (ht : t^d = -c) (hd : (d : K) ≠ 0) (hc : ε c ≠ 0)
    (hprim : ε b = 0 → ε u ≠ 0)
    (hz : ε (u-b^2*t) = 0) :
    ε (secantSum d u (b^2*t)) ≠ 0 := by
  have hu : ε u = (ε b)^2 * ε t := by
    simpa only [map_sub, map_mul, map_pow, sub_eq_zero] using hz
  have hb : ε b ≠ 0 := by
    intro hzero
    exact hprim hzero (by simpa only [hzero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul] using hu)
  have htd : (ε t)^d = -(ε c) := by
    simpa only [map_pow, map_neg] using congrArg ε ht
  have hd0 : d ≠ 0 := by
    intro hzero
    exact hd (by simp [hzero])
  have ht0 : ε t ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow hd0] at htd
    exact hc (neg_eq_zero.mp htd.symm)
  have hu0 : ε u ≠ 0 := hu.symm ▸ mul_ne_zero (pow_ne_zero _ hb) ht0
  rw [map_secant, map_mul, map_pow, ← hu, secant_self]
  exact mul_ne_zero hd (pow_ne_zero _ hu0)
theorem even_numerator_order
    {R K : Type*} [CommRing R] [IsDomain R] [Field K] (ε : R →+* K)
    (ord : R → ℤ)
    (hunit : ∀ z, ε z ≠ 0 → ord z = 0)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → ord (a*b) = ord a + ord b)
    (d : ℕ) (c u b t w : R)
    (ht : t^d = -c) (hd : (d : K) ≠ 0) (hc : ε c ≠ 0)
    (hprim : ε b = 0 → ε u ≠ 0)
    (hw : w^2 = u^d+c*b^(2*d)) (hw0 : w ≠ 0) :
    Even (ord (u-b^2*t)) := by
  let q := secantSum d u (b^2*t)
  have hprod : (u-b^2*t)*q = w^2 := by
    change (u-b^2*t)*secantSum d u (b^2*t) = w^2
    rw [mul_comm, power_difference, mul_pow, ← pow_mul, ht, hw]
    ring
  by_cases hε : ε (u-b^2*t) = 0
  · have hq : ε q ≠ 0 := cofactor_unit_at_numerator_zero ε d c u b t ht hd hc hprim hε
    have hq0 : q ≠ 0 := fun e => hq (by simp [e])
    have hu0 : u-b^2*t ≠ 0 := by
      intro e
      exact pow_ne_zero _ hw0 (by simpa only [e, zero_mul] using hprod.symm)
    have hwOrd : ord (w^2) = ord w + ord w :=
      (congrArg ord (pow_two w)).trans (hmul _ _ hw0 hw0)
    refine ⟨ord w, ?_⟩
    calc
      ord (u-b^2*t) = ord (u-b^2*t) + ord q := by rw [hunit _ hq, add_zero]
      _ = ord ((u-b^2*t)*q) := (hmul _ _ hu0 hq0).symm
      _ = ord (w^2) := congrArg ord hprod
      _ = ord w + ord w := hwOrd
  · rw [hunit _ hε]
    exact ⟨0, by simp⟩
end DotFaltPointwiseDescent
end

-- FaltPrimitiveWeightedCurveCoordinates
section
namespace DotFaltRewrite
theorem primitive_weighted_curve_coordinates {d : ℕ} (ho : Odd d)
    {c : ℤ} {x y : ℚ} (h : y^2 = x^d + (c:ℚ)) :
    ∃ b : ℕ, ∃ u w : ℤ,
      0 < b ∧ u.natAbs.Coprime (b^2) ∧
      x = (u:ℚ)/(b:ℚ)^2 ∧ y = (w:ℚ)/(b:ℚ)^d ∧
      w^2 = u^d + c*(b:ℤ)^(2*d) := by
  obtain ⟨b,hb,hx,hy⟩ := weighted_denominators ho h
  have hq : (b:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hx' : x.num / (b:ℚ)^2 = x := by
    simpa only [hx, Nat.cast_pow] using x.num_div_den
  have hy' : y.num / (b:ℚ)^d = y := by
    simpa only [hy, Nat.cast_pow] using y.num_div_den
  refine ⟨b,x.num,y.num,hb,?_,hx'.symm,hy'.symm,?_⟩
  · simpa only [hx] using x.reduced
  have hs : ((y.num:ℚ)/(b:ℚ)^d)^2 = ((x.num:ℚ)/(b:ℚ)^2)^d + (c:ℚ) := by
    simpa only [hx',hy'] using h
  simp only [div_pow, ← pow_mul] at hs
  rw [mul_comm d 2] at hs
  have he : (y.num:ℚ)^2 = (x.num:ℚ)^d + (c:ℚ)*(b:ℚ)^(2*d) := by
    have hB := pow_ne_zero (2*d) hq
    calc
      (y.num:ℚ)^2 = ((y.num:ℚ)^2 / (b:ℚ)^(2*d)) * (b:ℚ)^(2*d) :=
        (div_mul_cancel₀ _ hB).symm
      _ = ((x.num:ℚ)^d/(b:ℚ)^(2*d)+(c:ℚ)) * (b:ℚ)^(2*d) := congrArg
        (fun z : ℚ => z*(b:ℚ)^(2*d)) hs
      _ = (x.num:ℚ)^d + (c:ℚ)*(b:ℚ)^(2*d) := by
        rw [add_mul, div_mul_cancel₀ _ hB]
  exact_mod_cast he
end DotFaltRewrite
end

-- FaltSquareClasses
section
open scoped nonZeroDivisors
namespace DotFaltSquareClasses
variable {A B C : Type*} [CommGroup A] [CommGroup B] [CommGroup C]
def squarePrincipalImage (p : A →* B) : Set (A ⧸ (powMonoidHom (α := A) 2).range) :=
  QuotientGroup.mk' (powMonoidHom (α := A) 2).range '' {x | ∃ I : B, p x = I ^ 2}
theorem finite_squarePrincipalImage [Finite C] (p : A →* B) (cl : B →* C)
    (hcl : ∀ I : B, cl I = 1 → ∃ t : A, p t = I)
    {U : Type*} [Finite U] (u : U → A)
    (hu : ∀ x, p x = 1 → ∃ i : U, ∃ t : A, x = u i * t ^ 2) :
    (squarePrincipalImage p).Finite := by
  classical
  let P := {z : A × B // p z.1 = z.2 ^ 2}
  let label : P → C := fun z => cl z.1.2
  let L := Set.range label
  have hex (c : L) : ∃ z : P, label z = c.1 := c.2
  choose rep hrep using hex
  let q := QuotientGroup.mk' (powMonoidHom (α := A) 2).range
  let out : L × U → A ⧸ (powMonoidHom (α := A) 2).range :=
    fun z => q ((rep z.1).1.1 * u z.2)
  refine (Set.finite_range out).subset ?_
  rintro _ ⟨x, ⟨I, hx⟩, rfl⟩
  change q x ∈ Set.range out
  let c : L := ⟨cl I, ⟨⟨(x, I), hx⟩, rfl⟩⟩
  let y : A := (rep c).1.1
  let J : B := (rep c).1.2
  have hy : p y = J ^ 2 := (rep c).2
  have hc : cl J = cl I := hrep c
  have hone : cl (I / J) = 1 := by rw [map_div, hc, div_self']
  obtain ⟨t, ht⟩ := hcl _ hone
  have ht' : p t ^ 2 * p y = p x := by
    rw [ht, hy, hx, ← mul_pow]
    simp
  have hz : p (x / (t ^ 2 * y)) = 1 := by
    rw [map_div, map_mul, map_pow, ht', div_self']
  obtain ⟨i, w, hw⟩ := hu _ hz
  have hfinal : x = (y * u i) * (t * w) ^ 2 := by
    calc
      x = x / (t ^ 2 * y) * (t ^ 2 * y) := by simp
      _ = (y * u i) * (t * w) ^ 2 := by rw [hw, mul_pow]; ac_rfl
  refine ⟨(c, i), ?_⟩
  change q (y * u i) = q x
  have hsq : q ((t * w) ^ 2) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨t * w, rfl⟩
  simpa only [map_mul, hsq, mul_one] using congrArg q hfinal.symm
theorem finite_fractional_ideal_squareclasses (R : Type*) [CommRing R] [IsDomain R]
    [Finite (ClassGroup R)] {U : Type*} [Finite U] (u : U → (FractionRing R)ˣ)
    (hu : ∀ x, toPrincipalIdeal R (FractionRing R) x = 1 →
      ∃ i : U, ∃ t : (FractionRing R)ˣ, x = u i * t ^ 2) :
    (squarePrincipalImage (toPrincipalIdeal R (FractionRing R))).Finite := by
  refine finite_squarePrincipalImage _ (ClassGroup.mk (FractionRing R)) ?_ u hu
  intro I hI
  have e : ClassGroup.mk (FractionRing R) 1 = ClassGroup.mk (FractionRing R) I := by
    rw [map_one, hI]
  obtain ⟨t, ht⟩ := ClassGroup.mk_eq_mk.mp e
  exact ⟨t, by simpa using ht⟩
theorem fractional_ideal_isSquare_of_even (R : Type*) [CommRing R] [IsDedekindDomain R]
    (I : (FractionalIdeal R⁰ (FractionRing R))ˣ)
    (hEven : ∀ v : IsDedekindDomain.HeightOneSpectrum R,
      Even (FractionalIdeal.count (FractionRing R) v I.val)) :
    ∃ J : (FractionalIdeal R⁰ (FractionRing R))ˣ, I = J ^ 2 := by
  classical
  let f (v : IsDedekindDomain.HeightOneSpectrum R) : FractionalIdeal R⁰ (FractionRing R) :=
    (v.asIdeal : FractionalIdeal R⁰ (FractionRing R)) ^
      ((FractionalIdeal.count (FractionRing R) v I.val) / 2)
  have hn (v : IsDedekindDomain.HeightOneSpectrum R) : f v ≠ 0 :=
    zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)
  have hf : Function.HasFiniteMulSupport f := by
    change {v | ¬ f v = 1}.Finite
    rw [← Filter.eventually_cofinite]
    filter_upwards [FractionalIdeal.finite_factors I.val] with v hv
    simp [f, hv]
  let J := Units.mk0 (∏ᶠ v, f v) (finprod_ne_zero hn)
  refine ⟨J, Units.ext ?_⟩
  change I.val = (∏ᶠ v, f v) ^ 2
  rw [finprod_pow hf, ← FractionalIdeal.finprod_heightOneSpectrum_factorization' (FractionRing R) I.ne_zero]
  refine finprod_congr (fun v => ?_)
  dsimp [f]
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  obtain ⟨k, hk⟩ := hEven v
  omega
end DotFaltSquareClasses
end

-- FaltSquareClassUnits
section
open scoped nonZeroDivisors
namespace DotFaltSquareClasses
theorem trivial_principal_from_unit (R : Type*) [CommRing R] [IsDomain R]
    (x : (FractionRing R)ˣ) (hx : toPrincipalIdeal R (FractionRing R) x = 1) :
    ∃ a : Rˣ, Units.map (algebraMap R (FractionRing R)).toMonoidHom a = x := by
  have lift (z : (FractionRing R)ˣ) (hz : toPrincipalIdeal R (FractionRing R) z = 1) :
      ∃ a : R, algebraMap R (FractionRing R) a = (z : FractionRing R) := by
    apply (FractionalIdeal.mem_one_iff R⁰).mp
    have eq := congrArg Units.val hz
    rw [coe_toPrincipalIdeal, Units.val_one] at eq
    rw [← eq]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨a, ha⟩ := lift x hx
  obtain ⟨b, hb⟩ := lift x⁻¹ (by rw [map_inv, hx, inv_one])
  have hab : a * b = 1 := (IsFractionRing.injective R (FractionRing R)) <| by
    rw [map_mul, ha, hb, map_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, Units.ext ha⟩
theorem finite_squareclasses_of_units_fg (R : Type*) [CommRing R] [IsDomain R]
    [Finite (ClassGroup R)] [Group.FG Rˣ] :
    (squarePrincipalImage (toPrincipalIdeal R (FractionRing R))).Finite := by
  classical
  let S := (powMonoidHom (α := Rˣ) 2).range
  let Q := Rˣ ⧸ S
  have : Finite Q := Subgroup.finiteIndex_iff_finite_quotient.mp
    (Subgroup.finiteIndex_range_powMonoidHom_of_fg Rˣ (n := 2) (by decide))
  have hsurj (q : Q) : ∃ z : Rˣ, (z : Q) = q := QuotientGroup.mk_surjective q
  choose rep hr using hsurj
  let f := Units.map (algebraMap R (FractionRing R)).toMonoidHom
  refine finite_fractional_ideal_squareclasses R (f ∘ rep) ?_
  intro x hx
  obtain ⟨a, ha⟩ := trivial_principal_from_unit R x hx
  let q : Q := (a : Q)
  have h : ((a / rep q : Rˣ) : Q) = 1 := by
    rw [QuotientGroup.mk_div, hr, div_self']
  obtain ⟨v, hv⟩ := (QuotientGroup.eq_one_iff _).mp h
  refine ⟨q, f v, ?_⟩
  change v ^ 2 = a / rep q at hv
  rw [← ha, Function.comp_apply, ← map_pow, ← map_mul, hv]
  congr 1
  exact (mul_div_cancel (rep q) a).symm
end DotFaltSquareClasses
end

-- FaltSquareClassFiniteS
section
open scoped nonZeroDivisors
namespace DotFaltSquareClasses
variable {G V T : Type*} [Group G] [Group T]
theorem finite_supported_classes [Finite T] (v : V → G →* T) (S : Set V)
    (hS : S.Finite) (h0 : Set.Finite {x : G | ∀ w, v w x = 1}) :
    Set.Finite {x : G | ∀ w ∉ S, v w x = 1} := by
  have : Finite S := hS
  let H : Subgroup G := {
    carrier := {x | ∀ w ∉ S, v w x = 1}
    one_mem' := fun w _ => map_one _
    mul_mem' := fun ha hb w hw => by rw [map_mul, ha w hw, hb w hw, one_mul]
    inv_mem' := fun ha w hw => by rw [map_inv, ha w hw, inv_one] }
  let r : H →* (S → T) := {
    toFun x w := v w x
    map_one' := funext fun w => map_one _
    map_mul' a b := funext fun w => map_mul _ _ _ }
  have hker : Finite r.ker := by
    have : Finite {x : G | ∀ w, v w x = 1} := h0
    refine Finite.of_injective (f := fun k : r.ker =>
      (⟨(k.val : G), fun w => ?_⟩ : {x : G | ∀ w, v w x = 1})) ?_
    · by_cases hw : w ∈ S
      · exact congrFun k.property ⟨w, hw⟩
      · exact k.val.property w hw
    · intro a b hab
      have e : (a.val : G) = (b.val : G) := congrArg (fun x : {x : G | ∀ w, v w x = 1} => x.val) hab
      exact Subtype.ext (Subtype.ext e)
  exact (r.finite_iff_finite_ker_range.mpr ⟨hker, inferInstance⟩ : Finite H)
section Arithmetic
variable (R : Type*) [CommRing R] [IsDedekindDomain R]
abbrev SquareQ := (FractionRing R)ˣ ⧸ (powMonoidHom (α := (FractionRing R)ˣ) 2).range
noncomputable def countParity (w : IsDedekindDomain.HeightOneSpectrum R) :
    (FractionRing R)ˣ →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd
    ((FractionalIdeal.count (FractionRing R) w (toPrincipalIdeal R (FractionRing R) x).val : ℤ) : ZMod 2)
  map_one' := by simp [FractionalIdeal.count_one]
  map_mul' a b := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
    rw [map_mul, Units.val_mul, FractionalIdeal.count_mul (FractionRing R) w
      (toPrincipalIdeal R (FractionRing R) a).ne_zero
      (toPrincipalIdeal R (FractionRing R) b).ne_zero, Int.cast_add]
    rfl
private theorem countParity_sq (w : IsDedekindDomain.HeightOneSpectrum R)
    (x : (FractionRing R)ˣ) : countParity R w (x ^ 2) = 1 := by
  change Multiplicative.ofAdd
    ((FractionalIdeal.count (FractionRing R) w
      (toPrincipalIdeal R (FractionRing R) (x ^ 2)).val : ℤ) : ZMod 2) =
    Multiplicative.ofAdd (0 : ZMod 2)
  apply congrArg (Multiplicative.ofAdd : ZMod 2 → Multiplicative (ZMod 2))
  rw [map_pow, Units.val_pow_eq_pow_val, FractionalIdeal.count_pow, Int.cast_mul]
  have h2 : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
  change (2 : ZMod 2) * _ = 0
  rw [h2, zero_mul]
noncomputable def parity (w : IsDedekindDomain.HeightOneSpectrum R) :
    SquareQ R →* Multiplicative (ZMod 2) :=
  QuotientGroup.lift (powMonoidHom (α := (FractionRing R)ˣ) 2).range (countParity R w)
    (fun z hz => by
      obtain ⟨x, hx⟩ := hz
      change x ^ 2 = z at hx
      change countParity R w z = 1
      rw [← hx]
      exact countParity_sq R w x)
theorem finite_arithmetic_parity_classes [Finite (ClassGroup R)] [Group.FG Rˣ]
    (S : Set (IsDedekindDomain.HeightOneSpectrum R)) (hS : S.Finite) :
    Set.Finite {q : SquareQ R | ∀ w ∉ S, parity R w q = 1} := by
  apply finite_supported_classes (parity R) S hS
  refine (finite_squareclasses_of_units_fg R).subset ?_
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨x, fractional_ideal_isSquare_of_even R _ (fun w => ?_), rfl⟩
  have h : parity R w (x : SquareQ R) = 1 := hq w
  rw [parity, QuotientGroup.lift_mk] at h
  change ((FractionalIdeal.count (FractionRing R) w (toPrincipalIdeal R (FractionRing R) x).val : ℤ) : ZMod 2) = 0 at h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  exact ⟨k, hk.trans (two_mul k)⟩
end Arithmetic
end DotFaltSquareClasses
end

-- FaltPointwiseFractionalCountDraft
section
open scoped nonZeroDivisors
namespace DotFaltPointwiseDescent
open FractionalIdeal IsDedekindDomain
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
noncomputable def fieldOrder (v : HeightOneSpectrum R) (a : FractionRing R) : ℤ :=
  FractionalIdeal.count (FractionRing R) v (spanSingleton R⁰ a)
theorem fieldOrder_mul (v : HeightOneSpectrum R) (a b : FractionRing R)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    fieldOrder v (a*b) = fieldOrder v a + fieldOrder v b := by
  unfold fieldOrder
  rw [map_mul, FractionalIdeal.count_mul _ _ (spanSingleton_ne_zero_iff.mpr ha)
    (spanSingleton_ne_zero_iff.mpr hb)]
theorem fieldOrder_of_not_mem (v : HeightOneSpectrum R) (r : R)
    (h : r ∉ v.asIdeal) : fieldOrder v (algebraMap R (FractionRing R) r) = 0 := by
  have hr : r ≠ 0 := fun e => h (e ▸ v.asIdeal.zero_mem)
  have hI : (Ideal.span {r} : Ideal R) ≠ 0 := by
    intro e
    have hr' : r ∈ (0 : Ideal R) := e ▸ Ideal.mem_span_singleton_self r
    exact hr (by simpa using hr')
  unfold fieldOrder
  rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coeIdeal _ _ hI]
  have hcount : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors = 0 := by
    by_contra hn
    have hd : v.asIdeal ∣ Ideal.span {r} :=
      Associates.mk_le_mk_iff_dvd.mp (Associates.le_of_count_ne_zero v.associates_irreducible hn)
    exact h (Ideal.dvd_span_singleton.mp hd)
  simp only [hcount, Nat.cast_zero]
theorem integer_reduction_primitive {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [CharP K p] (b : ℕ) (u : ℤ)
    (hu : u.natAbs.Coprime (b^2)) (hb : (b : K) = 0) :
    (u : K) ≠ 0 := by
  let e : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have hb' : (b : ZMod p) = 0 := by
    apply e.injective
    simpa only [map_natCast, map_zero] using hb
  intro hz
  have hz' : (u : ZMod p) = 0 := by
    apply e.injective
    simpa only [map_intCast, map_zero] using hz
  have hbd := (ZMod.natCast_eq_zero_iff b p).mp hb'
  have hud := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hz')
  have hd := Nat.dvd_gcd hud (dvd_pow hbd (by decide : (2:ℕ) ≠ 0))
  rw [hu.gcd_eq_one] at hd
  exact (Fact.out : p.Prime).not_dvd_one hd
theorem weighted_numerator_count_even {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [CharP K p] [CharZero R]
    (v : HeightOneSpectrum R) (ε : R →+* K)
    (hker : ∀ r, ε r = 0 ↔ r ∈ v.asIdeal)
    (d b : ℕ) (c u w : ℤ) (t : R)
    (ht : t^d = -(c:R)) (hd : (d:K) ≠ 0) (hc : (c:K) ≠ 0)
    (hu : u.natAbs.Coprime (b^2))
    (hw : w^2 = u^d+c*(b:ℤ)^(2*d)) (hw0 : w ≠ 0) :
    Even (fieldOrder v (algebraMap R (FractionRing R) ((u:R)-(b:R)^2*t))) := by
  refine even_numerator_order ε (fun z => fieldOrder v (algebraMap R (FractionRing R) z))
      ?_ ?_ d (c:R) (u:R) (b:R) t (w:R) ht hd ?_ ?_ ?_ ?_
  · intro z hz
    exact fieldOrder_of_not_mem v z (fun h => hz ((hker z).mpr h))
  · intro a b ha hb
    let i : R →+* FractionRing R := algebraMap R (FractionRing R)
    have hi : Function.Injective i := IsFractionRing.injective R (FractionRing R)
    have hia : i a ≠ 0 := fun hz => ha (hi (hz.trans (map_zero i).symm))
    have hib : i b ≠ 0 := fun hz => hb (hi (hz.trans (map_zero i).symm))
    change fieldOrder v (i (a*b)) = fieldOrder v (i a) + fieldOrder v (i b)
    rw [map_mul, fieldOrder_mul v _ _ hia hib]
  · simpa only [map_intCast] using hc
  · intro hb
    simpa only [map_intCast] using integer_reduction_primitive b u hu
      (by simpa only [map_natCast] using hb)
  · exact_mod_cast hw
  · exact_mod_cast hw0
theorem even_order_weighted_sub (v : HeightOneSpectrum R)
    (x t a b : FractionRing R) (hb : b ≠ 0)
    (hx : x = a/b^2) (ha : a-b^2*t ≠ 0)
    (he : Even (fieldOrder v (a-b^2*t))) :
    Even (fieldOrder v (x-t)) := by
  have hp : (x-t)*b^2 = a-b^2*t := by
    rw [hx, sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hb), mul_comm t]
  have hxt : x-t ≠ 0 := by
    intro hz
    exact ha (by simpa only [hz, zero_mul] using hp.symm)
  have hbOrd : fieldOrder v (b^2) = fieldOrder v b + fieldOrder v b :=
    (congrArg (fieldOrder v) (pow_two b)).trans (fieldOrder_mul v b b hb hb)
  have h := congrArg (fieldOrder v) hp
  rw [fieldOrder_mul v _ _ hxt (pow_ne_zero _ hb), hbOrd] at h
  obtain ⟨q,hq⟩ := he
  exact ⟨q-fieldOrder v b, by omega⟩
end DotFaltPointwiseDescent
end

-- FaltRationalMumfordSupportParityDraft
section
open scoped BigOperators
namespace DotFaltMumford
theorem nonintegral_support_difference_even
    {F : Type*} [Field F] (ν : F → ℤ)
    (νzero : ν 0 = 0) (νneg : ∀ a, ν (-a) = ν a)
    (νpow : ∀ a (n : ℕ), ν (a^n) = (n:ℤ)*ν a)
    (νadd : ∀ a b, a ≠ 0 → b ≠ 0 → ν a < ν b → ν (a+b) = ν a)
    (d : ℕ) (hd : Odd d) (c α β γ : F)
    (hc : 0 ≤ ν c) (hα : 0 ≤ ν α) (hβ : ν β < 0)
    (h : γ^2=β^d+c) :
    Even (ν (α-β)) := by
  have hd0 : 0 < d := by
    obtain ⟨n,hn⟩ := hd
    omega
  have hβ0 : β ≠ 0 := by
    intro e
    rw [e,νzero] at hβ
    exact (lt_irrefl _ hβ)
  have hpowneg : ν (β^d) < 0 := by
    rw [νpow]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hd0) hβ
  have hval : ν (β^d+c) = ν (β^d) := by
    by_cases hc0 : c = 0
    · simp only [hc0,add_zero]
    · exact νadd _ _ (pow_ne_zero _ hβ0) hc0 (hpowneg.trans_le hc)
  have hdeq := congrArg ν h
  rw [hval,νpow,νpow] at hdeq
  norm_num at hdeq
  have hdif : ν (α-β) = ν β := by
    by_cases ha0 : α = 0
    · rw [ha0,zero_sub,νneg]
    · rw [show α-β = -β+α by ring, νadd _ _ (neg_ne_zero.mpr hβ0) ha0
        (by rw [νneg]; exact hβ.trans_le hα), νneg]
  rw [hdif]
  obtain ⟨n,hn⟩ := hd
  have hdn : (d:ℤ) = 2*(n:ℤ)+1 := by exact_mod_cast hn
  refine ⟨ν γ-(n:ℤ)*ν β,?_⟩
  rw [hdn,add_mul,mul_assoc,one_mul] at hdeq
  omega
theorem even_inertia_sum {I : Type*} (s : Finset I) (r w : I → ℤ)
    (h : ∀ i ∈ s, Even (r i)) : Even (∑ i ∈ s, w i*r i) := by
  classical
  let a : I → ℤ := fun i => if hi : i ∈ s then Classical.choose (h i hi) else 0
  refine ⟨∑ i ∈ s, w i*a i,?_⟩
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have ha : r i = a i + a i := by
    simpa only [a, dif_pos hi] using Classical.choose_spec (h i hi)
  rw [ha,mul_add]
end DotFaltMumford
end

-- FaltRelativeNormOrderParity
section
open scoped nonZeroDivisors BigOperators Classical
open IsDedekindDomain DotFaltPointwiseDescent
namespace DotFaltMumford
noncomputable local instance fractionRingLiftForProofFaltRelativeNormOrderParity {A K : Type*} [CommRing A] [Field K] [Algebra A K] [FaithfulSMul A K] : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
theorem count_prime_ideal_product
    {R I : Type*} [CommRing R] [IsDedekindDomain R]
    (p : HeightOneSpectrum R) (s : Finset I) (q : I → HeightOneSpectrum R)
    (n : I → ℕ) :
    FractionalIdeal.count (FractionRing R) p
        (↑(∏ i ∈ s, (q i).asIdeal ^ n i) : FractionalIdeal R⁰ (FractionRing R)) =
      ∑ i ∈ s, if q i = p then (n i : ℤ) else 0 := by
  classical
  let k : Ideal R →+* FractionalIdeal R⁰ (FractionRing R) :=
    FractionalIdeal.coeIdealHom R⁰ (FractionRing R)
  change FractionalIdeal.count (FractionRing R) p
      (k (∏ i ∈ s, (q i).asIdeal ^ n i)) = _
  rw [map_prod]
  rw [FractionalIdeal.count_prod]
  · apply Finset.sum_congr rfl
    intro i _
    rw [map_pow, FractionalIdeal.count_pow]
    change (n i : ℤ)*FractionalIdeal.count (FractionRing R) p
      (↑(q i).asIdeal : FractionalIdeal R⁰ (FractionRing R)) = _
    rw [FractionalIdeal.count_maximal]
    split_ifs <;> simp
  · intro i _
    rw [map_pow]
    exact pow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr (q i).ne_bot)
section Relative
variable {R S : Type*}
    [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
theorem relative_intNorm_ne_zero (a : S) (ha : a ≠ 0) :
    Algebra.intNorm R S a ≠ 0 := by
  intro h
  have he : Ideal.relNorm R (Ideal.span {a} : Ideal S) = ⊥ := by
    rw [Ideal.relNorm_singleton,h,Ideal.span_singleton_zero]
  exact ha (Ideal.span_singleton_eq_bot.mp (Ideal.relNorm_eq_bot_iff.mp he))
theorem fieldOrder_intNorm_of_prime_factors {I : Type*}
    (v : HeightOneSpectrum R) (s : Finset I)
    (P : I → HeightOneSpectrum S) (p : I → HeightOneSpectrum R)
    (e : I → ℕ) (a : S)
    (hP : ∀ i ∈ s, (P i).asIdeal.IsMaximal)
    (hp : ∀ i ∈ s, (p i).asIdeal.IsMaximal)
    (hlying : ∀ i ∈ s, (P i).asIdeal.LiesOver (p i).asIdeal)
    (hfactor : (Ideal.span {a} : Ideal S) = ∏ i ∈ s, (P i).asIdeal ^ e i) :
    fieldOrder v (algebraMap R (FractionRing R) (Algebra.intNorm R S a)) =
      ∑ i ∈ s, if p i = v then (((P i).asIdeal.inertiaDeg R * e i : ℕ) : ℤ) else 0 := by
  classical
  unfold fieldOrder
  rw [← FractionalIdeal.coeIdeal_span_singleton, ← Ideal.relNorm_singleton (R := R), hfactor]
  rw [relNorm_finite_prime_factorization s (fun i => (P i).asIdeal)
    (fun i => (p i).asIdeal) e hP hp hlying]
  exact count_prime_ideal_product v s p (fun i => (P i).asIdeal.inertiaDeg R * e i)
theorem fieldOrder_intNorm_ratio_even_of_prime_factors {I : Type*}
    (v : HeightOneSpectrum R) (s : Finset I)
    (P : I → HeightOneSpectrum S) (p : I → HeightOneSpectrum R)
    (e f : I → ℕ) (a b : S)
    (hP : ∀ i ∈ s, (P i).asIdeal.IsMaximal)
    (hp : ∀ i ∈ s, (p i).asIdeal.IsMaximal)
    (hlying : ∀ i ∈ s, (P i).asIdeal.LiesOver (p i).asIdeal)
    (hfa : (Ideal.span {a} : Ideal S) = ∏ i ∈ s, (P i).asIdeal ^ e i)
    (hfb : (Ideal.span {b} : Ideal S) = ∏ i ∈ s, (P i).asIdeal ^ f i)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hpar : ∀ i ∈ s, p i = v → Even ((e i:ℤ)-(f i:ℤ))) :
    Even (fieldOrder v (algebraMap R (FractionRing R) (Algebra.intNorm R S a) /
      algebraMap R (FractionRing R) (Algebra.intNorm R S b))) := by
  classical
  let A := algebraMap R (FractionRing R) (Algebra.intNorm R S a)
  let B := algebraMap R (FractionRing R) (Algebra.intNorm R S b)
  have hnA : Algebra.intNorm R S a ≠ 0 := relative_intNorm_ne_zero a ha
  have hnB : Algebra.intNorm R S b ≠ 0 := relative_intNorm_ne_zero b hb
  have hA : A ≠ 0 := fun h => hnA (IsFractionRing.injective R (FractionRing R)
    (h.trans (map_zero (algebraMap R (FractionRing R))).symm))
  have hB : B ≠ 0 := fun h => hnB (IsFractionRing.injective R (FractionRing R)
    (h.trans (map_zero (algebraMap R (FractionRing R))).symm))
  have hd := fieldOrder_mul v (A/B) B (div_ne_zero hA hB) hB
  rw [div_mul_cancel₀ _ hB] at hd
  have he : fieldOrder v (A/B) = fieldOrder v A-fieldOrder v B := by omega
  change Even (fieldOrder v (A/B))
  rw [he, fieldOrder_intNorm_of_prime_factors v s P p e a hP hp hlying hfa,
    fieldOrder_intNorm_of_prime_factors v s P p f b hP hp hlying hfb, ← Finset.sum_sub_distrib]
  have hsum :
      (∑ i ∈ s, ((if p i = v then (((P i).asIdeal.inertiaDeg R * e i : ℕ) : ℤ) else 0) -
        (if p i = v then (((P i).asIdeal.inertiaDeg R * f i : ℕ) : ℤ) else 0))) =
      ∑ i ∈ s, (if p i = v then ((P i).asIdeal.inertiaDeg R : ℤ) else 0) *
        (if p i = v then ((e i:ℤ)-(f i:ℤ)) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : p i = v <;> simp [h, mul_sub]
  rw [hsum]
  apply even_inertia_sum
  intro i hi
  split_ifs with h
  · exact hpar i hi h
  · exact ⟨0,by simp⟩
end Relative
end DotFaltMumford
end

-- FaltCanonicalRelativeNormParity
section
open scoped nonZeroDivisors BigOperators
open IsDedekindDomain DotFaltPointwiseDescent Function
namespace DotFaltMumford
noncomputable local instance fractionRingLiftForProofFaltCanonicalRelativeNormParity {A K : Type*} [CommRing A] [Field K] [Algebra A K] [FaithfulSMul A K] : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
noncomputable def integralPrimeExponent {S : Type*} [CommRing S] [IsDedekindDomain S]
    (P : HeightOneSpectrum S) (a : S) : ℕ :=
  (Associates.mk P.asIdeal).count (Associates.mk (Ideal.span {a})).factors
private theorem principalIdeal_ne_zero {S : Type*} [CommRing S]
    (a : S) (ha : a ≠ 0) : (Ideal.span {a} : Ideal S) ≠ 0 := by
  intro h
  have hh : a ∈ (Ideal.span {a} : Ideal S) := Ideal.mem_span_singleton_self a
  rw [h] at hh
  exact ha (by simpa using hh)
theorem fieldOrder_integral_ratio_eq_exponent_sub
    {S : Type*} [CommRing S] [IsDedekindDomain S] (P : HeightOneSpectrum S)
    (a b : S) (ha : a ≠ 0) (hb : b ≠ 0) :
    fieldOrder P (algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b) =
      (integralPrimeExponent P a : ℤ) - (integralPrimeExponent P b : ℤ) := by
  let A := algebraMap S (FractionRing S) a
  let B := algebraMap S (FractionRing S) b
  have hA : A ≠ 0 := fun h => ha (IsFractionRing.injective S (FractionRing S)
    (h.trans (map_zero (algebraMap S (FractionRing S))).symm))
  have hB : B ≠ 0 := fun h => hb (IsFractionRing.injective S (FractionRing S)
    (h.trans (map_zero (algebraMap S (FractionRing S))).symm))
  have hh := fieldOrder_mul P (A/B) B (div_ne_zero hA hB) hB
  rw [div_mul_cancel₀ _ hB] at hh
  have hcnt (r : S) (hr : r ≠ 0) :
      fieldOrder P (algebraMap S (FractionRing S) r) = integralPrimeExponent P r := by
    unfold fieldOrder integralPrimeExponent
    rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coeIdeal _ _ (principalIdeal_ne_zero r hr)]
  change fieldOrder P (A/B) = _
  rw [show fieldOrder P (A/B) = fieldOrder P A-fieldOrder P B by omega]
  rw [hcnt a ha,hcnt b hb]
theorem exists_common_integral_prime_factors
    {S : Type*} [CommRing S] [IsDedekindDomain S] (a b : S) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ s : Finset (HeightOneSpectrum S),
      (Ideal.span {a} : Ideal S) = ∏ P ∈ s, P.asIdeal ^ integralPrimeExponent P a ∧
      (Ideal.span {b} : Ideal S) = ∏ P ∈ s, P.asIdeal ^ integralPrimeExponent P b := by
  classical
  let A : Ideal S := Ideal.span {a}
  let B : Ideal S := Ideal.span {b}
  have hA : A ≠ 0 := principalIdeal_ne_zero a ha
  have hB : B ≠ 0 := principalIdeal_ne_zero b hb
  have hfA := Ideal.hasFiniteMulSupport hA
  have hfB := Ideal.hasFiniteMulSupport hB
  let s := hfA.toFinset ∪ hfB.toFinset
  have hsA : mulSupport (fun P : HeightOneSpectrum S => P.maxPowDividing A) ⊆ ↑s := by
    intro P hP
    exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset hfA).mpr hP)
  have hsB : mulSupport (fun P : HeightOneSpectrum S => P.maxPowDividing B) ⊆ ↑s := by
    intro P hP
    exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset hfB).mpr hP)
  refine ⟨s,?_,?_⟩
  · have h := Ideal.finprod_heightOneSpectrum_factorization hA
    rw [finprod_eq_prod_of_mulSupport_subset _ hsA] at h
    exact h.symm
  · have h := Ideal.finprod_heightOneSpectrum_factorization hB
    rw [finprod_eq_prod_of_mulSupport_subset _ hsB] at h
    exact h.symm
theorem fieldOrder_norm_ratio_even
    {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    (v : HeightOneSpectrum R) (p : HeightOneSpectrum S → HeightOneSpectrum R)
    (hP : ∀ P : HeightOneSpectrum S, P.asIdeal.IsMaximal) (hp : ∀ P : HeightOneSpectrum S, (p P).asIdeal.IsMaximal)
    (hlying : ∀ P : HeightOneSpectrum S, P.asIdeal.LiesOver (p P).asIdeal)
    (a b : S) (ha : a ≠ 0) (hb : b ≠ 0)
    (hpar : ∀ P, p P = v → Even (fieldOrder P
      (algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b))) :
    Even (fieldOrder v (algebraMap R (FractionRing R) (Algebra.intNorm R S a) /
      algebraMap R (FractionRing R) (Algebra.intNorm R S b))) := by
  obtain ⟨s,hfa,hfb⟩ := exists_common_integral_prime_factors a b ha hb
  have h := fieldOrder_intNorm_ratio_even_of_prime_factors v s id p
    (fun P => integralPrimeExponent P a) (fun P => integralPrimeExponent P b)
    a b (fun P _ => hP P) (fun P _ => hp P) (fun P _ => hlying P) hfa hfb ha hb
    (fun P _ hPv => by rw [← fieldOrder_integral_ratio_eq_exponent_sub P a b ha hb]; exact hpar P hPv)
  exact h
end DotFaltMumford
end

-- FaltAmbientRelativeNormParity
section
open scoped nonZeroDivisors
open IsDedekindDomain DotFaltPointwiseDescent
namespace DotFaltMumford
noncomputable local instance fractionRingLiftForProofFaltAmbientRelativeNormParity {A K : Type*} [CommRing A] [Field K] [Algebra A K] [FaithfulSMul A K] : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
section Under
variable {R S : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra.IsIntegral R S]
def contractHeightOne (P : HeightOneSpectrum S) : HeightOneSpectrum R :=
  ⟨P.asIdeal.under R,
    P.isPrime.comap (algebraMap R S),
    Ideal.IsIntegral.under_ne_bot R P.ne_bot⟩
theorem contractHeightOne_liesOver (P : HeightOneSpectrum S) :
    P.asIdeal.LiesOver (contractHeightOne (R := R) P).asIdeal := by
  exact (Ideal.liesOver_iff _ _).mpr rfl
theorem contractHeightOne_isMaximal (P : HeightOneSpectrum S) :
    (contractHeightOne (R := R) P).asIdeal.IsMaximal := by
  letI : P.asIdeal.IsMaximal := P.isPrime.isMaximal P.ne_bot
  exact Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) P.asIdeal
end Under
section Ambient
variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable def ambientFieldOrder (P : HeightOneSpectrum R) (x : K) : ℤ :=
  FractionalIdeal.count K P (FractionalIdeal.spanSingleton R⁰ x)
theorem ambientFieldOrder_integral_ratio
    (P : HeightOneSpectrum R) (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    ambientFieldOrder P (algebraMap R K a / algebraMap R K b) =
      (integralPrimeExponent P a : ℤ) - integralPrimeExponent P b := by
  let A := algebraMap R K a
  let B := algebraMap R K b
  have hA : A ≠ 0 := fun h => ha (IsFractionRing.injective R K
    (h.trans (map_zero (algebraMap R K)).symm))
  have hB : B ≠ 0 := fun h => hb (IsFractionRing.injective R K
    (h.trans (map_zero (algebraMap R K)).symm))
  have hm (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
      ambientFieldOrder P (x*y) = ambientFieldOrder P x + ambientFieldOrder P y := by
    unfold ambientFieldOrder
    rw [map_mul, FractionalIdeal.count_mul _ _
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx)
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy)]
  have hh := hm (A/B) B (div_ne_zero hA hB) hB
  rw [div_mul_cancel₀ _ hB] at hh
  have hcnt (r : R) (hr : r ≠ 0) :
      ambientFieldOrder P (algebraMap R K r) = integralPrimeExponent P r := by
    have hI : (Ideal.span {r} : Ideal R) ≠ 0 := by
      intro h
      have hh : r ∈ (Ideal.span {r} : Ideal R) := Ideal.mem_span_singleton_self r
      rw [h] at hh
      exact hr (by simpa using hh)
    unfold ambientFieldOrder integralPrimeExponent
    rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coeIdeal _ _ hI]
  change ambientFieldOrder P (A/B) = _
  have h := show ambientFieldOrder P (A/B) = ambientFieldOrder P A-ambientFieldOrder P B by omega
  exact h.trans (congrArg₂ (· - ·) (hcnt a ha) (hcnt b hb))
end Ambient
section Tower
variable {R S K L : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S]
    [Module.IsTorsionFree R S] [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    [Field K] [Field L] [Algebra R K] [Algebra S L] [IsFractionRing R K] [IsFractionRing S L]
    [Algebra K L] [Algebra R L] [IsScalarTower R S L] [IsScalarTower R K L]
    [IsIntegralClosure S R L] [FiniteDimensional K L]
theorem ambientFieldOrder_norm_ratio_even (v : HeightOneSpectrum R)
    (a b : S) (ha : a ≠ 0) (hb : b ≠ 0)
    (hpar : ∀ P : HeightOneSpectrum S, contractHeightOne (R := R) P = v →
      Even (ambientFieldOrder P (algebraMap S L a / algebraMap S L b))) :
    Even (ambientFieldOrder v (Algebra.norm K (algebraMap S L a / algebraMap S L b))) := by
  let p : HeightOneSpectrum S → HeightOneSpectrum R := contractHeightOne
  have hpar' (P : HeightOneSpectrum S) (hP : p P = v) :
      Even (fieldOrder P (algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b)) := by
    rw [fieldOrder_integral_ratio_eq_exponent_sub P a b ha hb,
      ← ambientFieldOrder_integral_ratio (K := L) P a b ha hb]
    exact hpar P hP
  have h := fieldOrder_norm_ratio_even v p (fun P => P.isPrime.isMaximal P.ne_bot)
    (fun P => contractHeightOne_isMaximal (R := R) P)
    (fun P => contractHeightOne_liesOver (R := R) P) a b ha hb hpar'
  have ha' : Algebra.intNorm R S a ≠ 0 := relative_intNorm_ne_zero a ha
  have hb' : Algebra.intNorm R S b ≠ 0 := relative_intNorm_ne_zero b hb
  rw [fieldOrder_integral_ratio_eq_exponent_sub _ _ _ ha' hb'] at h
  let A := algebraMap S L a
  let B := algebraMap S L b
  have hB : B ≠ 0 := fun hz => hb (IsFractionRing.injective S L
    (hz.trans (map_zero (algebraMap S L)).symm))
  have hn (r : S) : Algebra.norm K (algebraMap S L r) =
      algebraMap R K (Algebra.intNorm R S r) := by
    rw [Algebra.algebraMap_intNorm (L := L)]
  have hNB : Algebra.norm K B ≠ 0 := by
    change Algebra.norm K (algebraMap S L b) ≠ 0
    rw [hn]
    exact fun hz => hb' (IsFractionRing.injective R K
      (hz.trans (map_zero (algebraMap R K)).symm))
  have hd : Algebra.norm K (A/B) = Algebra.norm K A / Algebra.norm K B := by
    apply (eq_div_iff hNB).mpr
    rw [← map_mul, div_mul_cancel₀ _ hB]
  change Even (ambientFieldOrder v (Algebra.norm K (A/B)))
  rw [hd]
  change Even (ambientFieldOrder v
    (Algebra.norm K (algebraMap S L a) / Algebra.norm K (algebraMap S L b)))
  rw [hn a, hn b, ambientFieldOrder_integral_ratio _ _ _ ha' hb']
  exact h
end Tower
end DotFaltMumford
end

-- FaltAmbientFieldOrderValuation
section
namespace DotFaltMumford
open FractionalIdeal IsDedekindDomain
open scoped nonZeroDivisors
variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
theorem ambientFieldOrder_mul (v : HeightOneSpectrum R) (a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ambientFieldOrder v (a*b) = ambientFieldOrder v a + ambientFieldOrder v b := by
  unfold ambientFieldOrder
  rw [map_mul, FractionalIdeal.count_mul _ _ (spanSingleton_ne_zero_iff.mpr ha)
    (spanSingleton_ne_zero_iff.mpr hb)]
theorem valuation_eq_exp_neg_ambientFieldOrder_of_int (v : HeightOneSpectrum R)
    (a : R) (ha : a ≠ 0) :
    v.valuation K (algebraMap R K a) =
      WithZero.exp (-ambientFieldOrder v (algebraMap R K a)) := by
  have hI : (Ideal.span {a} : Ideal R) ≠ 0 := by
    intro e
    exact ha (by simpa [e] using (Ideal.mem_span_singleton_self a : a ∈ Ideal.span {a}))
  rw [v.valuation_of_algebraMap, v.intValuation_if_neg ha]
  unfold ambientFieldOrder
  rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coeIdeal _ _ hI]
theorem valuation_eq_exp_neg_ambientFieldOrder (v : HeightOneSpectrum R) (x : K)
    (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-ambientFieldOrder v x) := by
  obtain ⟨a,b,hb,hx'⟩ := IsFractionRing.div_surjective R x
  let i : R →+* K := algebraMap R K
  have hi : Function.Injective i := IsFractionRing.injective R K
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb' : i b ≠ 0 := fun h => hb0 (hi (h.trans (map_zero i).symm))
  change i a / i b = x at hx'
  have ha : a ≠ 0 := by
    intro h
    exact hx (by rw [← hx',h,map_zero,zero_div])
  have hprod : x*i b = i a := by rw [← hx', div_mul_cancel₀ _ hb']
  have horder := congrArg (ambientFieldOrder v) hprod
  rw [ambientFieldOrder_mul v x (i b) hx hb'] at horder
  rw [← hx', Valuation.map_div, valuation_eq_exp_neg_ambientFieldOrder_of_int v _ ha,
    valuation_eq_exp_neg_ambientFieldOrder_of_int v _ hb0, ← WithZero.exp_sub, hx']
  congr 1
  dsimp only [i] at horder ⊢
  omega
theorem ambientFieldOrder_mem_valuationSubring_iff (v : HeightOneSpectrum R) (x : K)
    (hx : x ≠ 0) :
    x ∈ (v.valuation K).valuationSubring ↔ 0 ≤ ambientFieldOrder v x := by
  rw [Valuation.mem_valuationSubring_iff, valuation_eq_exp_neg_ambientFieldOrder v x hx,
    WithZero.exp_le_one_iff, neg_nonpos]
theorem ambientFieldOrder_pow (v : HeightOneSpectrum R) (x : K) (hx : x ≠ 0)
    (n : ℕ) : ambientFieldOrder v (x^n) = (n : ℤ)*ambientFieldOrder v x := by
  induction n with
  | zero =>
    have H := ambientFieldOrder_mul v (1 : K) 1 one_ne_zero one_ne_zero
    simp only [one_mul] at H
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    omega
  | succ n ih =>
    rw [pow_succ,ambientFieldOrder_mul v _ _ (pow_ne_zero _ hx) hx, ih,Nat.cast_succ]
    ring
theorem ambientFieldOrder_add_of_lt (v : HeightOneSpectrum R) (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : ambientFieldOrder v x < ambientFieldOrder v y) :
    x+y ≠ 0 ∧ ambientFieldOrder v (x+y) = ambientFieldOrder v x := by
  have hν : v.valuation K y < v.valuation K x := by
    rw [valuation_eq_exp_neg_ambientFieldOrder v y hy,valuation_eq_exp_neg_ambientFieldOrder v x hx,
      WithZero.exp_lt_exp]
    omega
  have H := (v.valuation K).map_add_eq_of_lt_left hν
  have hn : x+y ≠ 0 := by
    intro ht
    rw [ht,map_zero,valuation_eq_exp_neg_ambientFieldOrder v x hx] at H
    exact WithZero.exp_ne_zero H.symm
  rw [valuation_eq_exp_neg_ambientFieldOrder v _ hn,valuation_eq_exp_neg_ambientFieldOrder v x hx,
    WithZero.exp_inj] at H
  exact ⟨hn, by omega⟩
theorem ambientFieldOrder_add_of_ne (v : HeightOneSpectrum R) (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : ambientFieldOrder v x ≠ ambientFieldOrder v y) :
    x+y ≠ 0 ∧ ambientFieldOrder v (x+y) = min (ambientFieldOrder v x) (ambientFieldOrder v y) := by
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [min_eq_left h.le]
    exact ambientFieldOrder_add_of_lt v x y hx hy h
  · rw [min_eq_right h.le,add_comm]
    exact ambientFieldOrder_add_of_lt v y x hy hx h
@[simp] theorem ambientFieldOrder_zero (v : HeightOneSpectrum R) :
    ambientFieldOrder v (0 : K) = 0 := by
  simp only [ambientFieldOrder,FractionalIdeal.spanSingleton_zero,FractionalIdeal.count_zero]
theorem ambientFieldOrder_neg (v : HeightOneSpectrum R) (x : K) :
    ambientFieldOrder v (-x) = ambientFieldOrder v x := by
  by_cases hx : x = 0
  · rw [hx,neg_zero]
  · have H := (v.valuation K).map_neg x
    rw [valuation_eq_exp_neg_ambientFieldOrder v _ (neg_ne_zero.mpr hx),
      valuation_eq_exp_neg_ambientFieldOrder v _ hx,WithZero.exp_inj] at H
    omega
theorem ambientFieldOrder_pow_all (v : HeightOneSpectrum R) (x : K) (n : ℕ) :
    ambientFieldOrder v (x^n) = (n : ℤ)*ambientFieldOrder v x := by
  by_cases hx : x = 0
  · by_cases hn : n = 0
    · simpa only [hn,pow_zero,Nat.cast_zero,zero_mul] using
        (ambientFieldOrder_pow v (1 : K) one_ne_zero 0)
    · simp only [hx,zero_pow hn,ambientFieldOrder_zero,mul_zero]
  · exact ambientFieldOrder_pow v x hx n
theorem ambientFieldOrder_mem_valuationSubring (v : HeightOneSpectrum R) (x : K) :
    x ∈ (v.valuation K).valuationSubring ↔ 0 ≤ ambientFieldOrder v x := by
  by_cases hx : x = 0
  · simp [hx,(v.valuation K).valuationSubring.zero_mem]
  · exact ambientFieldOrder_mem_valuationSubring_iff v x hx
end DotFaltMumford
end

-- FaltEqualAffineClassPrincipalDifference
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped nonZeroDivisors BigOperators
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_divisor_difference_of_equal_class_principal
    (I J P Q : Ideal (CurveAffineIntegers g c)) (hI : I≠⊥) (hJ : J≠⊥) (hP : P≠⊥) (hQ : Q≠⊥)
    (he : affineDivisorClass g c (affineDivisorOfIdeal g c I-affineDivisorOfIdeal g c J)=
       affineDivisorClass g c (affineDivisorOfIdeal g c P-affineDivisorOfIdeal g c Q)) :
    ∃ a b : (CurveAffineIntegers g c), a≠0 ∧ b≠0 ∧
      (affineDivisorOfIdeal g c I-affineDivisorOfIdeal g c J)-
      (affineDivisorOfIdeal g c P-affineDivisorOfIdeal g c Q)=
      affineDivisorOfIdeal g c (Ideal.span {a})-affineDivisorOfIdeal g c (Ideal.span {b}) := by
  let D := affineDivisorOfIdeal g c
  let C := affineDivisorClass g c
  change C (D I-D J)=C (D P-D Q) at he
  have he' : C (D I)-C (D J)=C (D P)-C (D Q) := by simpa only [map_sub] using he
  have hClass : C (D (I*Q))=C (D (P*J)) := by
    rw [show D (I*Q)=D I+D Q from affine_divisor_of_ideal_mul g c I Q hI hQ,
      show D (P*J)=D P+D J from affine_divisor_of_ideal_mul g c P J hP hJ,map_add,map_add]
    calc
      _ = (C (D I)-C (D J))+(C (D J)+C (D Q)) := by abel
      _ = (C (D P)-C (D Q))+(C (D J)+C (D Q)) := by rw [he']
      _ = _ := by abel
  let K₁ : (Ideal (CurveAffineIntegers g c))⁰ := ⟨I*Q,mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero hI hQ)⟩
  let K₀ : (Ideal (CurveAffineIntegers g c))⁰ := ⟨P*J,mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero hP hJ)⟩
  have hmk : ClassGroup.mk0 K₁=ClassGroup.mk0 K₀ := by
    have h₁ := class_of_affine_divisor_of_ideal g c (I*Q) (mul_ne_zero hI hQ)
    have h₀ := class_of_affine_divisor_of_ideal g c (P*J) (mul_ne_zero hP hJ)
    change C (D (I*Q))=Additive.ofMul (ClassGroup.mk0 K₁) at h₁
    change C (D (P*J))=Additive.ofMul (ClassGroup.mk0 K₀) at h₀
    exact congrArg Additive.toMul (h₁.symm.trans (hClass.trans h₀))
  obtain ⟨b,a,hb,ha,hEq⟩ := ClassGroup.mk0_eq_mk0_iff.mp hmk
  have hnA : (Ideal.span ({a} : Set (CurveAffineIntegers g c)))≠⊥ := fun h => ha (Ideal.span_singleton_eq_bot.mp h)
  have hnB : (Ideal.span ({b} : Set (CurveAffineIntegers g c)))≠⊥ := fun h => hb (Ideal.span_singleton_eq_bot.mp h)
  have h := congrArg D hEq
  change D (Ideal.span {b}*(I*Q))=D (Ideal.span {a}*(P*J)) at h
  rw [show D (Ideal.span {b}*(I*Q))=D (Ideal.span {b})+(D I+D Q) by
        exact (affine_divisor_of_ideal_mul g c _ _ hnB (mul_ne_zero hI hQ)).trans
          (congrArg (D (Ideal.span {b})+·) (affine_divisor_of_ideal_mul g c I Q hI hQ)),
      show D (Ideal.span {a}*(P*J))=D (Ideal.span {a})+(D P+D J) by
        exact (affine_divisor_of_ideal_mul g c _ _ hnA (mul_ne_zero hP hJ)).trans
          (congrArg (D (Ideal.span {a})+·) (affine_divisor_of_ideal_mul g c P J hP hJ))] at h
  refine ⟨a,b,ha,hb,?_⟩
  change (D I-D J)-(D P-D Q)=D (Ideal.span {a})-D (Ideal.span {b})
  calc
    _ = (D (Ideal.span {b})+(D I+D Q))-(D (Ideal.span {b})+(D P+D J)) := by abel
    _ = _ := by rw [h]; abel
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem prime_exponent_eq_affine_divisor_coeff (p : (HeightOneSpectrum (CurveAffineIntegers g c))) (a : (CurveAffineIntegers g c)) (ha : a≠0) :
    integralPrimeExponent p a=(affineDivisorOfIdeal g c (Ideal.span {a}) p).toNat := by
  classical
  have hI : (Ideal.span ({a} : Set (CurveAffineIntegers g c)))≠⊥ := fun h => ha (Ideal.span_singleton_eq_bot.mp h)
  rw [affine_divisor_of_ideal_coeff,Int.toNat_natCast]
  unfold integralPrimeExponent
  rw [Associates.factors_mk _ hI,Associates.count_some (Associates.irreducible_mk.mpr p.irreducible),
    ←Multiset.count_map_eq_count' _ _ Subtype.val_injective,Associates.map_subtype_coe_factors',
    factors_eq_normalizedFactors,←Multiset.count_map_eq_count' _ _ (Associates.mk_injective (M:=Ideal (CurveAffineIntegers g c)))]
end DotFaltMumford
end
