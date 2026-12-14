import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk038

-- FaltEqualWeightPrincipalMoveOffTest
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped BigOperators nonZeroDivisors
namespace DotFaltMumford
open DotFaltIncidence DotFaltReciprocity DotFaltAffineIntegral
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualAffinePrincipalDivisor (a b : (CurveAffineIntegers g c)) : ActualAffineDivisor g c :=
  affineDivisorOfIdeal g c (Ideal.span {a})-affineDivisorOfIdeal g c (Ideal.span {b})
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_principal_divisor_coeff_order
    {K : Type*} [Field K] [Algebra (CurveAffineIntegers g c) K] [IsFractionRing (CurveAffineIntegers g c) K]
    (p : (HeightOneSpectrum (CurveAffineIntegers g c))) (a b : (CurveAffineIntegers g c)) (ha : a≠0) (hb : b≠0) :
    actualAffinePrincipalDivisor g c a b p=
      ambientFieldOrder p (algebraMap (CurveAffineIntegers g c) K a/algebraMap (CurveAffineIntegers g c) K b) := by
  classical
  have h₁ := prime_exponent_eq_affine_divisor_coeff g c p a ha
  have h₂ := prime_exponent_eq_affine_divisor_coeff g c p b hb
  rw [affine_divisor_of_ideal_coeff,Int.toNat_natCast] at h₁ h₂
  rw [actualAffinePrincipalDivisor,Finsupp.sub_apply,ambientFieldOrder_integral_ratio _ a b ha hb,
    h₁,h₂,affine_divisor_of_ideal_coeff,affine_divisor_of_ideal_coeff]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_principal_divisor_of_equal_fraction
    {K : Type*} [Field K] [Algebra (CurveAffineIntegers g c) K] [IsFractionRing (CurveAffineIntegers g c) K]
    (a b A B : (CurveAffineIntegers g c)) (ha : a≠0) (hb : b≠0) (hA : A≠0) (hB : B≠0)
    (h : algebraMap (CurveAffineIntegers g c) K a/algebraMap (CurveAffineIntegers g c) K b=algebraMap (CurveAffineIntegers g c) K A/algebraMap (CurveAffineIntegers g c) K B) :
    actualAffinePrincipalDivisor g c a b=actualAffinePrincipalDivisor g c A B := by
  ext p
  rw [affine_principal_divisor_coeff_order (K:=K) g c p a b ha hb,
    affine_principal_divisor_coeff_order (K:=K) g c p A B hA hB,h]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_span_divisor_coeff_zero_iff (p : (HeightOneSpectrum (CurveAffineIntegers g c))) (a : (CurveAffineIntegers g c)) (ha : a≠0) :
    affineDivisorOfIdeal g c (Ideal.span {a}) p=0 ↔ a∉p.asIdeal := by
  classical
  let I : Ideal (CurveAffineIntegers g c) := Ideal.span {a}
  have hI : I≠⊥ := fun h => ha (Ideal.span_singleton_eq_bot.mp h)
  constructor
  · intro hp haP
    have hle : I≤p.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr haP
    have hh := prime_ideal_mem_of_prod_le p.asIdeal p.prime (normalizedFactors I)
      (fun q hq => prime_of_normalized_factor _ hq) (by rwa [Ideal.prod_normalizedFactors_eq_self hI])
    have hn := Multiset.count_pos.mpr hh
    rw [affine_divisor_of_ideal_coeff] at hp
    exact (ne_of_gt hn) (by exact_mod_cast hp)
  · intro hn
    by_contra hne
    exact hn (affine_divisor_of_ideal_nonzero_coeff_ideal_le g c I p hI hne (Ideal.mem_span_singleton_self a))
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_principal_divisor_degree_zero_weight_eq (a b : (CurveAffineIntegers g c)) (ha : a≠0) (hb : b≠0)
    (h : affineDivisorDegree g c (actualAffinePrincipalDivisor g c a b)=0) :
    (actualSectionNorm g c (Fact.out : c≠0) a).natDegree=
      (actualSectionNorm g c (Fact.out : c≠0) b).natDegree := by
  rw [actualAffinePrincipalDivisor,map_sub,affine_divisor_of_ideal_degree,affine_divisor_of_ideal_degree,
    affine_degree_span_eq_norm g c a ha,affine_degree_span_eq_norm g c b hb] at h
  omega
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem equal_weight_principal_fraction_moved_off_test
    (a₀ b₀ : (CurveAffineIntegers g c)) (ha₀ : a₀≠0) (hb₀ : b₀≠0)
    (hdeg : affineDivisorDegree g c (actualAffinePrincipalDivisor g c a₀ b₀)=0)
    (S T : Finset (HeightOneSpectrum (CurveAffineIntegers g c))) (hTS : T⊆S)
    (ht : ∀ p∈T,actualAffinePrincipalDivisor g c a₀ b₀ p=0)
    (n : (HeightOneSpectrum (CurveAffineIntegers g c))→ℕ) (hn : ∀ p∉S,n p=0)
    (hbound : ∀ p,-actualAffinePrincipalDivisor g c a₀ b₀ p≤(n p:ℤ))
    (hnT : ∀ p∈T,n p=0)
    (P : S→ℚ[X]) (hP : ∀ i,algebraMap ℚ[X] (CurveAffineIntegers g c) (P i)∈i.val.asIdeal)
    (hm : ∀ i,(P i).Monic) (hcost : 0<∑ i:S,(P i).natDegree*(n i.val+1))
    (m : ℕ) (hlarge : 2*(∑ i:S,(P i).natDegree*(n i.val+1))+(2*g+1)≤m) :
    ∃ a b : (CurveAffineIntegers g c), a≠0 ∧ b≠0 ∧ actualAffinePrincipalDivisor g c a b=actualAffinePrincipalDivisor g c a₀ b₀ ∧
      (∀ p∈T,a∉p.asIdeal ∧ b∉p.asIdeal) ∧
      (actualSectionNorm g c (Fact.out : c≠0) a).natDegree=m ∧
      (actualSectionNorm g c (Fact.out : c≠0) b).natDegree=m := by
  classical
  let K := FractionRing (CurveAffineIntegers g c)
  let j := algebraMap (CurveAffineIntegers g c) K
  let h := j a₀ / j b₀
  have hj (u : (CurveAffineIntegers g c)) (hu : u≠0) : j u≠0 := fun he => hu ((IsFractionRing.injective (CurveAffineIntegers g c) K) (he.trans (map_zero _).symm))
  have h0 : h≠0 := div_ne_zero (hj a₀ ha₀) (hj b₀ hb₀)
  have hv (p : (HeightOneSpectrum (CurveAffineIntegers g c))) : p.valuation K h≤WithZero.exp (n p:ℤ) := by
    rw [valuation_eq_exp_neg_ambientFieldOrder p h h0]
    have ho := affine_principal_divisor_coeff_order (K:=K) g c p a₀ b₀ ha₀ hb₀
    change actualAffinePrincipalDivisor g c a₀ b₀ p=ambientFieldOrder p h at ho
    rw [←ho,WithZero.exp_le_exp]
    exact hbound p
  obtain ⟨U,V,a,hPole,hb,hjets,hrep,hShift⟩ := choose_actual_denominator_at_poles g c
    (Fact.out : c≠0) h h0 a₀ b₀ ha₀ hb₀ rfl S n hn hv P hP hm hcost m hlarge
  let b := algebraMap ℚ[X] (CurveAffineIntegers g c) U+algebraMap ℚ[X] (CurveAffineIntegers g c) V*yA (2*g+1) c
  have ha : a≠0 := fun hzero => h0 (by rw [hrep,hzero,map_zero,zero_div])
  have hh := affine_principal_divisor_of_equal_fraction (K:=K) g c a b a₀ b₀ ha hb ha₀ hb₀ hrep.symm
  have hnb : (actualSectionNorm g c (Fact.out : c≠0) b).natDegree=m :=
    (actual_section_weight_eq_norm_degree g c (Fact.out : c≠0) U V).trans hPole
  have hna : (actualSectionNorm g c (Fact.out : c≠0) a).natDegree=m :=
    (affine_principal_divisor_degree_zero_weight_eq g c a b ha hb (hh.symm ▸ hdeg)).trans hnb
  refine ⟨a,b,ha,hb,hh,?_,hna,hnb⟩
  intro p hp
  have hnbp : b∉p.asIdeal := by
    have h := (hjets ⟨p,hTS hp⟩).2
    change b∉p.asIdeal^(n p+1) at h
    simpa only [hnT p hp,zero_add,pow_one] using h
  have hbz := (affine_span_divisor_coeff_zero_iff g c p b hb).mpr hnbp
  have hd := congrArg (fun D : ActualAffineDivisor g c => D p) hh
  rw [ht p hp] at hd
  change affineDivisorOfIdeal g c (Ideal.span {a}) p-
    affineDivisorOfIdeal g c (Ideal.span {b}) p=0 at hd
  rw [hbz,sub_zero] at hd
  exact ⟨(affine_span_divisor_coeff_zero_iff g c p a ha).mp hd,hnbp⟩
end DotFaltMumford
end

-- FaltActualPrincipalJetCost
section
open Polynomial IsDedekindDomain
open scoped BigOperators
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def residueDegreeNat (p : (HeightOneSpectrum (CurveAffineIntegers g c))) : ℕ := Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ p.asIdeal)
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_ideal_divisor_nonnegative (I : Ideal (CurveAffineIntegers g c)) (p : (HeightOneSpectrum (CurveAffineIntegers g c))) :
    0≤affineDivisorOfIdeal g c I p := by rw [affine_divisor_of_ideal_coeff]; positivity
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_divisor_degree_as_sum (D : ActualAffineDivisor g c) :
    affineDivisorDegree g c D=∑ p∈D.support,D p*(residueDegreeNat g c p:ℤ) := by
  simp only [affineDivisorDegree,Finsupp.liftAddHom_apply,Finsupp.sum,intZsmulHom,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,zsmul_eq_mul,residueDegreeNat,Int.cast_id]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_ideal_degree_as_sum_on_support (I : Ideal (CurveAffineIntegers g c)) :
    let D := affineDivisorOfIdeal g c I
    ∑ p∈D.support,residueDegreeNat g c p*(D p).toNat=actualAffineIdealDegree g c I := by
  intro D
  have H := affine_divisor_of_ideal_degree g c I
  change affineDivisorDegree g c D=(actualAffineIdealDegree g c I:ℤ) at H
  rw [affine_divisor_degree_as_sum] at H
  apply Int.ofNat_injective
  change ((∑ p∈D.support,residueDegreeNat g c p*(D p).toNat : ℕ):ℤ)=(actualAffineIdealDegree g c I:ℤ)
  push_cast
  rw [←H]
  apply Finset.sum_congr rfl
  intro p _
  rw [Int.toNat_of_nonneg (affine_ideal_divisor_nonnegative g c I p),mul_comm]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_ideal_degree_sum_on_subset (I : Ideal (CurveAffineIntegers g c)) (S : Finset (HeightOneSpectrum (CurveAffineIntegers g c))) :
    ∑ p∈S,residueDegreeNat g c p*(affineDivisorOfIdeal g c I p).toNat≤actualAffineIdealDegree g c I := by
  classical
  let D := affineDivisorOfIdeal g c I
  let F := fun p : (HeightOneSpectrum (CurveAffineIntegers g c)) => residueDegreeNat g c p*(D p).toNat
  have hh : ∑ p∈S∩D.support,F p=∑ p∈S,F p := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro p hS hp
    have hn : p∉D.support := fun hd => hp (Finset.mem_inter.mpr ⟨hS,hd⟩)
    simp [F,Finsupp.notMem_support_iff.mp hn]
  change ∑ p∈S,F p≤_
  rw [←hh,←affine_ideal_degree_as_sum_on_support g c I]
  exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_principal_jet_cost_le (I J P Q : Ideal (CurveAffineIntegers g c)) (S : Finset (HeightOneSpectrum (CurveAffineIntegers g c)))
    (hS : ∀ p∈S,(affineDivisorOfIdeal g c I-affineDivisorOfIdeal g c J) p≠0 ∨
                (affineDivisorOfIdeal g c P-affineDivisorOfIdeal g c Q) p≠0) :
    let D := affineDivisorOfIdeal g c I-affineDivisorOfIdeal g c J
    ∑ p∈S,residueDegreeNat g c p*((-D p).toNat+1) ≤
      actualAffineIdealDegree g c I+2*actualAffineIdealDegree g c J+
      actualAffineIdealDegree g c P+actualAffineIdealDegree g c Q := by
  intro D
  let A := affineDivisorOfIdeal g c I
  let B := affineDivisorOfIdeal g c J
  let X := affineDivisorOfIdeal g c P
  let Y := affineDivisorOfIdeal g c Q
  have hb (p : (HeightOneSpectrum (CurveAffineIntegers g c))) (hp : p∈S) :
      (-D p).toNat+1≤(A p).toNat+2*(B p).toNat+(X p).toNat+(Y p).toNat := by
    have hA := affine_ideal_divisor_nonnegative g c I p
    have hB := affine_ideal_divisor_nonnegative g c J p
    have hX := affine_ideal_divisor_nonnegative g c P p
    have hY := affine_ideal_divisor_nonnegative g c Q p
    have hh := hS p hp
    change 0≤A p at hA
    change 0≤B p at hB
    change 0≤X p at hX
    change 0≤Y p at hY
    simp only [Finsupp.sub_apply] at hh
    change A p-B p≠0 ∨ X p-Y p≠0 at hh
    change (-(A-B) p).toNat+1≤_
    rw [Finsupp.sub_apply]
    omega
  calc
    _ ≤ ∑ p∈S,residueDegreeNat g c p*((A p).toNat+2*(B p).toNat+(X p).toNat+(Y p).toNat) :=
      Finset.sum_le_sum fun p hp => Nat.mul_le_mul_left _ (hb p hp)
    _ = (∑ p∈S,residueDegreeNat g c p*(A p).toNat)+2*(∑ p∈S,residueDegreeNat g c p*(B p).toNat)+
        (∑ p∈S,residueDegreeNat g c p*(X p).toNat)+(∑ p∈S,residueDegreeNat g c p*(Y p).toNat) := by
          simp only [Nat.mul_add,Finset.sum_add_distrib,Finset.mul_sum]
          congr 3
          apply Finset.sum_congr rfl
          intro p _
          ring
    _ ≤ _ := by
      have hI := affine_ideal_degree_sum_on_subset g c I S
      have hJ := affine_ideal_degree_sum_on_subset g c J S
      have hP := affine_ideal_degree_sum_on_subset g c P S
      have hQ := affine_ideal_degree_sum_on_subset g c Q S
      dsimp only [A,B,X,Y]
      omega
end DotFaltMumford
end

-- FaltActualYMoveSectionShift
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltIncidence
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_y_move_shift_ordinate (t : ℚ) (z : (CurveAffineIntegers g c)) :
    (((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm (z*actualYMove g c t)).im=(((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm z).re-C t*(((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm z).im := by
  let A := (((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm z).re
  let B := (((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm z).im
  have hz : (algebraMap ℚ[X] (CurveAffineIntegers g c)) A+(algebraMap ℚ[X] (CurveAffineIntegers g c)) B*(yA (2*g+1) c)=z :=
    (quadraticAffineIntegralEquiv_pair g c (Fact.out : c≠0) A B).symm.trans (((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).apply_symm_apply z)
  have hF : (quadraticAffineIntegralEquiv g c (Fact.out : c≠0)) ⟨B*(((X:ℚ[X])^(2*g+1)+C c))-C t*A,A-C t*B⟩=z*actualYMove g c t := by
    have hh := quadraticAffineIntegralEquiv_pair g c (Fact.out : c≠0) (B*(((X:ℚ[X])^(2*g+1)+C c))-C t*A) (A-C t*B)
    change (quadraticAffineIntegralEquiv g c (Fact.out : c≠0)) ⟨B*(((X:ℚ[X])^(2*g+1)+C c))-C t*A,A-C t*B⟩=(algebraMap ℚ[X] (CurveAffineIntegers g c)) (B*(((X:ℚ[X])^(2*g+1)+C c))-C t*A)+(algebraMap ℚ[X] (CurveAffineIntegers g c)) (A-C t*B)*(yA (2*g+1) c) at hh
    rw [hh,←hz,actualYMove,map_sub,map_mul,map_mul,map_sub,map_mul,map_neg,←yA_sq (2*g+1) c]
    ring
  have he := congrArg (fun q : (CurveAffineIntegers g c) => (((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm q).im) hF
  simpa only [RingEquiv.symm_apply_apply] using he.symm
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_y_move_avoid_and_shift (T : Finset (HeightOneSpectrum (CurveAffineIntegers g c))) (a b : (CurveAffineIntegers g c))
    (ha : a≠0) (hb : b≠0) :
    ∃ t : ℚ,(∀ p∈T,actualYMove g c t∉p.asIdeal) ∧
      (((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm (a*actualYMove g c t)).im≠0 ∧
      (((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm (b*actualYMove g c t)).im≠0 := by
  have ha' : (((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm a).re≠0 ∨ (((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm a).im≠0 := by
    by_contra! h
    have hh : ((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm a=0 := QuadraticAlgebra.ext_iff.mpr h
    exact ha (((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm.injective (hh.trans (map_zero ((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm).symm))
  have hb' : (((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm b).re≠0 ∨ (((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm b).im≠0 := by
    by_contra! h
    have hh : ((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm b=0 := QuadraticAlgebra.ext_iff.mpr h
    exact hb (((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm.injective (hh.trans (map_zero ((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm).symm))
  obtain ⟨t,ht,h₁,h₂⟩ := exists_common_shift_avoiding_actual_primes g c T _ _ _ _ ha' hb'
  have hY : actualYMove g c t=(yA (2*g+1) c)-algebraMap ℚ (CurveAffineIntegers g c) t := by
    unfold actualYMove
    rw [map_neg,IsScalarTower.algebraMap_apply ℚ ℚ[X] (CurveAffineIntegers g c),Polynomial.algebraMap_eq]
    ring
  exact ⟨t,fun p hp => hY.symm ▸ ht p hp,
    (actual_y_move_shift_ordinate g c t a).symm ▸ h₁,
    (actual_y_move_shift_ordinate g c t b).symm ▸ h₂⟩
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_y_move_shift_norm_degree (t : ℚ) (z : (CurveAffineIntegers g c)) (hz : z≠0) :
    (actualSectionNorm g c (Fact.out : c≠0) (z*actualYMove g c t)).natDegree =
      (actualSectionNorm g c (Fact.out : c≠0) z).natDegree+(2*g+1) := by
  rw [actual_section_norm_degree_mul g c (Fact.out : c≠0) z _ hz (actual_y_move_ne_zero g c t),
    actual_y_move_norm_degree g c t]
end DotFaltMumford
end

-- FaltBoundedActualPrincipalPair
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped BigOperators
namespace DotFaltMumford
variable (g k : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_principal_divisor_common_factor (a b z : (CurveAffineIntegers g c)) (ha : a≠0) (hb : b≠0) (hz : z≠0) :
    actualAffinePrincipalDivisor g c (a*z) (b*z)=actualAffinePrincipalDivisor g c a b := by
  have hA : (Ideal.span ({a} : Set (CurveAffineIntegers g c)))≠⊥ := fun h => ha (Ideal.span_singleton_eq_bot.mp h)
  have hB : (Ideal.span ({b} : Set (CurveAffineIntegers g c)))≠⊥ := fun h => hb (Ideal.span_singleton_eq_bot.mp h)
  have hZ : (Ideal.span ({z} : Set (CurveAffineIntegers g c)))≠⊥ := fun h => hz (Ideal.span_singleton_eq_bot.mp h)
  unfold actualAffinePrincipalDivisor
  rw [←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_mul_span_singleton,
    affine_divisor_of_ideal_mul g c _ _ hA hZ,affine_divisor_of_ideal_mul g c _ _ hB hZ]
  abel
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem bounded_actual_principal_pair_for_test
    (I J P Q : Ideal (CurveAffineIntegers g c)) (a₀ b₀ : (CurveAffineIntegers g c)) (ha₀ : a₀≠0) (hb₀ : b₀≠0)
    (hD : actualAffinePrincipalDivisor g c a₀ b₀=affineDivisorOfIdeal g c I-affineDivisorOfIdeal g c J)
    (hdeg : affineDivisorDegree g c (actualAffinePrincipalDivisor g c a₀ b₀)=0)
    (T : Finset (HeightOneSpectrum (CurveAffineIntegers g c))) (hT : T.Nonempty)
    (hTest : ∀ p∈T,(affineDivisorOfIdeal g c P-affineDivisorOfIdeal g c Q) p≠0)
    (hDisj : ∀ p∈T,actualAffinePrincipalDivisor g c a₀ b₀ p=0)
    (N : ℕ) (hN : actualAffineIdealDegree g c I+2*actualAffineIdealDegree g c J+
      actualAffineIdealDegree g c P+actualAffineIdealDegree g c Q≤N)
    (hk : N+(2*g+1)≤k) :
    ∃ w₁ w₀ : CappedRationalSection g k c,
      actualAffinePrincipalDivisor g c w₁.elt w₀.elt=actualAffinePrincipalDivisor g c a₀ b₀ ∧
      (∀ p∈T,w₁.elt∉p.asIdeal ∧ w₀.elt∉p.asIdeal) ∧ w₁.pad=w₀.pad := by
  classical
  let D := actualAffinePrincipalDivisor g c a₀ b₀
  let S := D.support∪T
  let n := fun p : (HeightOneSpectrum (CurveAffineIntegers g c)) => (-D p).toNat
  have hTS : T⊆S := Finset.subset_union_right
  have hn (p : (HeightOneSpectrum (CurveAffineIntegers g c))) (hp : p∉S) : n p=0 := by
    have h : p∉D.support := fun hp' => hp (Finset.mem_union_left _ hp')
    simp [n,Finsupp.notMem_support_iff.mp h]
  have hs (p : (HeightOneSpectrum (CurveAffineIntegers g c))) (hp : p∈S) :
      (affineDivisorOfIdeal g c I-affineDivisorOfIdeal g c J) p≠0 ∨
      (affineDivisorOfIdeal g c P-affineDivisorOfIdeal g c Q) p≠0 := by
    rcases Finset.mem_union.mp hp with h|h
    · left
      rw [←hD]
      exact Finsupp.mem_support_iff.mp h
    · exact Or.inr (hTest p h)
  choose r hr hrd hri using fun p : S => actual_prime_projected_annihilator g c (Fact.out : c≠0) p.val
  have hcost : (∑ p:S,(r p).natDegree*(n p.val+1))≤N := by
    calc
      _ ≤ ∑ p:S,residueDegreeNat g c p.val*(n p.val+1) :=
        Finset.sum_le_sum fun p _ => Nat.mul_le_mul_right _ (hrd p)
      _ = ∑ p∈S,residueDegreeNat g c p*(n p+1) := Finset.sum_coe_sort S (fun p => residueDegreeNat g c p*(n p+1))
      _ ≤ _ := by
        have h := actual_principal_jet_cost_le g c I J P Q S hs
        dsimp only at h
        unfold n D
        rw [hD]
        exact h.trans hN
  have hpos : 0<∑ p:S,(r p).natDegree*(n p.val+1) := by
    obtain ⟨p,hp⟩ := hT
    let s : S := ⟨p,hTS hp⟩
    have hnz : (r s).natDegree≠0 := by
      intro h
      have h1 := eq_one_of_monic_natDegree_zero (hr s) h
      have he := hri s
      rw [h1,map_one] at he
      exact s.val.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr he)
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨s,Finset.mem_univ _,
      Nat.mul_pos (Nat.pos_of_ne_zero hnz) (Nat.succ_pos _)⟩
  let m := 2*N+(2*g+1)
  obtain ⟨a,b,ha,hb,he,hDisj',hA,hB⟩ := equal_weight_principal_fraction_moved_off_test g c
    a₀ b₀ ha₀ hb₀ hdeg S T hTS hDisj n hn (by intro p; dsimp [n,D]; omega)
    (by intro p hp; simp [n,D,hDisj p hp]) r hri hr hpos m (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hcost) _)
  obtain ⟨t,ht,hiA,hiB⟩ := actual_y_move_avoid_and_shift g c T a b ha hb
  let z := actualYMove g c t
  have hz : z≠0 := actual_y_move_ne_zero g c t
  have hcA : (actualSectionNorm g c (Fact.out : c≠0) (a*z)).natDegree≤2*k := by
    change (actualSectionNorm g c (Fact.out : c≠0) (a*actualYMove g c t)).natDegree≤_
    rw [actual_y_move_shift_norm_degree g c t a ha,hA]
    dsimp [m]; omega
  have hcB : (actualSectionNorm g c (Fact.out : c≠0) (b*z)).natDegree≤2*k := by
    change (actualSectionNorm g c (Fact.out : c≠0) (b*actualYMove g c t)).natDegree≤_
    rw [actual_y_move_shift_norm_degree g c t b hb,hB]
    dsimp [m]; omega
  obtain ⟨w₁,hw₁,hpad₁⟩ := capped_rational_section_exists_from_norm_bound g k c (a*z) hcA hiA
  obtain ⟨w₀,hw₀,hpad₀⟩ := capped_rational_section_exists_from_norm_bound g k c (b*z) hcB hiB
  refine ⟨w₁,w₀,?_,?_,?_⟩
  · rw [hw₁,hw₀,actual_principal_divisor_common_factor g c a b z ha hb hz,he]
  · intro p hp
    rw [hw₁,hw₀]
    refine ⟨?_,?_⟩
    · intro h
      rcases p.isPrime.mul_mem_iff_mem_or_mem.mp h with h|h
      · exact (hDisj' p hp).1 h
      · exact ht p hp h
    · intro h
      rcases p.isPrime.mul_mem_iff_mem_or_mem.mp h with h|h
      · exact (hDisj' p hp).2 h
      · exact ht p hp h
  · rw [hpad₁,hpad₀]
    change 2*k-(actualSectionNorm g c (Fact.out : c≠0) (a*actualYMove g c t)).natDegree =
      2*k-(actualSectionNorm g c (Fact.out : c≠0) (b*actualYMove g c t)).natDegree
    rw [actual_y_move_shift_norm_degree g c t a ha,actual_y_move_shift_norm_degree g c t b hb,hA,hB]
end DotFaltMumford
end

-- FaltSignedActualOrbitAffinePairSum
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped BigOperators Padic
namespace DotFaltMumford
open DotFaltActualTensorJet
variable {g k : ℕ} [Fact (Odd (2*g+1))] {c : ℚ} [Fact (c≠0)]
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 220000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
variable {K : Type} [NormedField K] [CharZero K]
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 220000 in
theorem multiset_sum_map_neg_eq {I : Type*} (T : Multiset I) (f : I → ℝ) :
    (T.map (fun x => -f x)).sum=-(T.map f).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp only [Multiset.map_cons,Multiset.sum_cons,ih,neg_add]
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 220000 in
theorem multiset_sum_map_sub_eq {I : Type*} (T : Multiset I) (f h : I → ℝ) :
    (T.map (fun x => f x-h x)).sum=(T.map f).sum-(T.map h).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp only [Multiset.map_cons,Multiset.sum_cons,ih]; ring
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 220000 in
theorem signed_actual_local_orbit_is_affine_pair_sum (w₁ w₀ : CappedRationalSection g k c)
    (hpad : w₁.pad=w₀.pad) (P : Ideal (CurveAffineIntegers g c)) :
    signedActualOrbitLog (K:=K) w₁ w₀ P =
      ((normalizedFactors w₁.ideal).map (localActualAffinePrimePair (K:=K) P)).sum-
      ((normalizedFactors w₀.ideal).map (localActualAffinePrimePair (K:=K) P)).sum := by
  let T := actualClosedOrbitPoints (K:=K) g c P
  let F (q : Ideal (CurveAffineIntegers g c)) (z : K × K) :=
    ((actualClosedOrbitPoints (K:=K) g c q).map (fun w => -Real.log
      (localProjectiveGraphDistance g z.1 z.2 w.1 w.2))).sum
  have hp (w : CappedRationalSection g k c) (z : K × K) :
      -w.localLog z.1 z.2 = ((normalizedFactors w.ideal).map (fun q => F q z)).sum-
        (w.pad:ℝ)*Real.log (graphDistanceToInfinity g z.1 z.2) := by
    unfold CappedRationalSection.localLog F
    simp only [multiset_sum_map_neg_eq]
    rw [neg_add,sub_eq_add_neg]
  have hF (z : K × K) : -w₁.localLog z.1 z.2+w₀.localLog z.1 z.2 =
      ((normalizedFactors w₁.ideal).map (fun q => F q z)).sum-
      ((normalizedFactors w₀.ideal).map (fun q => F q z)).sum := by
    have h₁ := hp w₁ z
    have h₀ := hp w₀ z
    rw [hpad] at h₁
    linarith only [h₁,h₀]
  unfold signedActualOrbitLog
  simp only [hF,multiset_sum_map_sub_eq]
  change (T.map (fun z => ((normalizedFactors w₁.ideal).map (fun q => F q z)).sum)).sum-
    (T.map (fun z => ((normalizedFactors w₀.ideal).map (fun q => F q z)).sum)).sum = _
  rw [multiset_double_sum_comm T (normalizedFactors w₁.ideal) (fun z q => F q z),
      multiset_double_sum_comm T (normalizedFactors w₀.ideal) (fun z q => F q z)]
  rfl
end DotFaltMumford
end

-- FaltActualAffinePairFiniteSupport
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped Padic BigOperators
namespace DotFaltMumford
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem multiset_finite_prime_sum_comm {X : Type*} (T : Multiset X) (S : Finset ℕ) (F : ℕ → X → ℝ) :
    (∑ p∈S,(T.map (F p)).sum)=
    (T.map (fun x => ∑ p∈S,F p x)).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons x T ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    rw [Finset.sum_add_distrib,ih]
variable {g : ℕ} [Fact (Odd (2*g+1))] {c : ℚ} [Fact (c≠0)]
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_prime_pair_finite_log_support (P Q : Ideal (CurveAffineIntegers g c))
    (hP : Prime P) (hQ : Prime Q) (hPQ : P≠Q) :
    ∃ S : Finset ℕ,Function.support (fun p => actualAffinePrimePairFinite p P Q)⊆↑S := by
  obtain ⟨S,hS⟩ := actual_pair_graph_finite_support P Q hP hQ hPQ
  refine ⟨S,?_⟩
  intro p hp
  by_contra hn
  apply hp
  change actualAffinePrimePairFinite p P Q=0
  by_cases h : Nat.Prime p
  · letI : Fact (Nat.Prime p) := ⟨h⟩
    rw [actualAffinePrimePairFinite,dif_pos h]
    unfold localActualAffinePrimePair
    apply multiset_sum_map_zero_of_each
    intro a ha
    apply multiset_sum_map_zero_of_each
    intro b hb
    rw [hS p hn a ha b hb,Real.log_one,neg_zero]
  · simp only [actualAffinePrimePairFinite,dif_neg h]
end DotFaltMumford
end

-- FaltSignedActualAdelicAffinePairSum
section
open UniqueFactorizationMonoid IsDedekindDomain
open scoped BigOperators Padic
namespace DotFaltMumford
variable {g k : ℕ} [Fact (Odd (2*g+1))] {c : ℚ} [Fact (c≠0)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem signed_actual_adelic_orbit_is_affine_pair_sum (w₁ w₀ : CappedRationalSection g k c)
    (hpad : w₁.pad=w₀.pad) (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P) (hw₁ : w₁.elt∉P) (hw₀ : w₀.elt∉P) :
    signedActualAdelicOrbitLog w₁ w₀ P =
      ((normalizedFactors w₁.ideal).map (actualAdelicAffinePrimePair P)).sum-
      ((normalizedFactors w₀.ideal).map (actualAdelicAffinePrimePair P)).sum := by
  classical
  let A := normalizedFactors w₁.ideal
  let B := normalizedFactors w₀.ideal
  let T := A.toFinset∪B.toFinset
  let F := fun p Q => actualAffinePrimePairFinite p P Q
  obtain ⟨S₀,hS₀⟩ := signed_actual_finite_support w₁ w₀ P hP hw₁ hw₀
  have hQ (Q : Ideal (CurveAffineIntegers g c)) (hq : Q∈T) :
      ∃ S : Finset ℕ,Function.support (fun p => F p Q)⊆↑S := by
    rcases Finset.mem_union.mp hq with hq₁|hq₀
    · have h := Multiset.mem_toFinset.mp hq₁
      exact affine_prime_pair_finite_log_support P Q hP (prime_of_normalized_factor _ h)
        (source_prime_distinct_of_test_nonzero w₁ P hw₁ Q h)
    · have h := Multiset.mem_toFinset.mp hq₀
      exact affine_prime_pair_finite_log_support P Q hP (prime_of_normalized_factor _ h)
        (source_prime_distinct_of_test_nonzero w₀ P hw₀ Q h)
  let S' (q : Ideal (CurveAffineIntegers g c)) : Finset ℕ := if hq : q∈T then (hQ q hq).choose else ∅
  let S := S₀∪T.biUnion S'
  have hS : Function.support (fun p => signedActualFiniteOrbitLog w₁ w₀ p P)⊆↑S :=
    fun p hp => Finset.mem_union_left _ (hS₀ hp)
  have hSF (q : Ideal (CurveAffineIntegers g c)) (hq : q∈T) : Function.support (fun p => F p q)⊆↑S := by
    intro p hp
    have hh : p∈S' q := by
      simpa only [S',dif_pos hq] using Finset.mem_coe.mp ((hQ q hq).choose_spec hp)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hq,hh⟩)
  have hf (p : ℕ) : signedActualFiniteOrbitLog w₁ w₀ p P=(A.map (F p)).sum-(B.map (F p)).sum := by
    by_cases hp : Nat.Prime p
    · letI : Fact p.Prime := ⟨hp⟩
      rw [signedActualFiniteOrbitLog_at_prime,
        signed_actual_local_orbit_is_affine_pair_sum (K:=PadicAlgCl p) w₁ w₀ hpad P]
      simp only [A,B,F,actualAffinePrimePairFinite,dif_pos hp]
    · have ha : (A.map (F p)).sum=0 := multiset_sum_map_zero_of_each _ _ (fun q _ => by
        simp only [F,actualAffinePrimePairFinite,dif_neg hp])
      have hb : (B.map (F p)).sum=0 := multiset_sum_map_zero_of_each _ _ (fun q _ => by
        simp only [F,actualAffinePrimePairFinite,dif_neg hp])
      rw [ha,hb,sub_zero,signedActualFiniteOrbitLog,dif_neg hp]
  rw [signed_actual_adelic_orbit_sum_eq_of_support w₁ w₀ P S hS,
    signed_actual_local_orbit_is_affine_pair_sum w₁ w₀ hpad P]
  simp only [hf,Finset.sum_sub_distrib,multiset_finite_prime_sum_comm]
  have hAF :
      ((A.map (fun q => ∑ p∈S,F p q)).sum)=((A.map (fun q => ∑ᶠ p : ℕ,F p q)).sum) := by
    congr 1
    apply Multiset.map_congr rfl
    intro q hq
    exact (finsum_eq_sum_of_support_subset _ (hSF q (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hq)))).symm
  have hBF :
      ((B.map (fun q => ∑ p∈S,F p q)).sum)=((B.map (fun q => ∑ᶠ p : ℕ,F p q)).sum) := by
    congr 1
    apply Multiset.map_congr rfl
    intro q hq
    exact (finsum_eq_sum_of_support_subset _ (hSF q (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hq)))).symm
  change (A.map (localActualAffinePrimePair (K:=ℂ) P)).sum-
      (B.map (localActualAffinePrimePair (K:=ℂ) P)).sum+
      ((A.map (fun q => ∑ p∈S,F p q)).sum-(B.map (fun q => ∑ p∈S,F p q)).sum)=_
  rw [hAF,hBF]
  unfold actualAdelicAffinePrimePair
  simp only [Multiset.sum_map_add]
  change (A.map (localActualAffinePrimePair (K:=ℂ) P)).sum-
      (B.map (localActualAffinePrimePair (K:=ℂ) P)).sum+
      ((A.map (fun q => ∑ᶠ p : ℕ,F p q)).sum-(B.map (fun q => ∑ᶠ p : ℕ,F p q)).sum) =
      ((A.map (localActualAffinePrimePair (K:=ℂ) P)).sum+(A.map (fun q => ∑ᶠ p : ℕ,F p q)).sum)-
      ((B.map (localActualAffinePrimePair (K:=ℂ) P)).sum+(B.map (fun q => ∑ᶠ p : ℕ,F p q)).sum)
  ring
end DotFaltMumford
end

-- FaltSignedActualOrbitInfinityPair
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped BigOperators Padic
namespace DotFaltMumford
open DotFaltActualTensorJet
variable {g k : ℕ} [Fact (Odd (2*g+1))] {c : ℚ} [Fact (c≠0)]
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 220000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
variable {K : Type} [NormedField K] [CharZero K]
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 220000 in
theorem signed_actual_local_orbit_with_infinity_pair_sum (w₁ w₀ : CappedRationalSection g k c)
    (P : Ideal (CurveAffineIntegers g c)) :
    signedActualOrbitLog (K:=K) w₁ w₀ P =
      ((normalizedFactors w₁.ideal).map (localActualAffinePrimePair (K:=K) P)).sum-
      ((normalizedFactors w₀.ideal).map (localActualAffinePrimePair (K:=K) P)).sum -
      ((w₁.pad:ℝ)-(w₀.pad:ℝ))*
        ((actualClosedOrbitPoints (K:=K) g c P).map (fun z => Real.log (graphDistanceToInfinity g z.1 z.2))).sum := by
  let T := actualClosedOrbitPoints (K:=K) g c P
  let F (q : Ideal (CurveAffineIntegers g c)) (z : K × K) :=
    ((actualClosedOrbitPoints (K:=K) g c q).map (fun w => -Real.log
      (localProjectiveGraphDistance g z.1 z.2 w.1 w.2))).sum
  have hp (w : CappedRationalSection g k c) (z : K × K) :
      -w.localLog z.1 z.2 = ((normalizedFactors w.ideal).map (fun q => F q z)).sum-
        (w.pad:ℝ)*Real.log (graphDistanceToInfinity g z.1 z.2) := by
    unfold CappedRationalSection.localLog F
    simp only [multiset_sum_map_neg_eq]
    rw [neg_add,sub_eq_add_neg]
  have hF (z : K × K) : -w₁.localLog z.1 z.2+w₀.localLog z.1 z.2 =
      ((normalizedFactors w₁.ideal).map (fun q => F q z)).sum-
      ((normalizedFactors w₀.ideal).map (fun q => F q z)).sum -
      ((w₁.pad:ℝ)-(w₀.pad:ℝ))*Real.log (graphDistanceToInfinity g z.1 z.2) := by
    have h₁ := hp w₁ z
    have h₀ := hp w₀ z
    linarith only [h₁,h₀]
  have hMul (s : ℝ) (f : K×K → ℝ) (A : Multiset (K×K)) :
      (A.map (fun z => s*f z)).sum=s*(A.map f).sum := by
    induction A using Multiset.induction_on with
    | empty => simp
    | cons x A ih => simp only [Multiset.map_cons,Multiset.sum_cons,ih,mul_add]
  unfold signedActualOrbitLog
  simp only [hF,multiset_sum_map_sub_eq,hMul]
  change (T.map (fun z => ((normalizedFactors w₁.ideal).map (fun q => F q z)).sum)).sum-
    (T.map (fun z => ((normalizedFactors w₀.ideal).map (fun q => F q z)).sum)).sum - _ = _
  rw [multiset_double_sum_comm T (normalizedFactors w₁.ideal) (fun z q => F q z),
      multiset_double_sum_comm T (normalizedFactors w₀.ideal) (fun z q => F q z)]
  rfl
end DotFaltMumford
end

-- FaltSignedActualAdelicInfinityPair
section
open UniqueFactorizationMonoid IsDedekindDomain
open scoped BigOperators Padic
namespace DotFaltMumford
open DotFaltActualTensorJet
variable {g k : ℕ} [Fact (Odd (2*g+1))] {c : ℚ} [Fact (c≠0)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def localActualOrbitInfinityLog {K : Type} [NormedField K] [CharZero K]
    (P : Ideal (CurveAffineIntegers g c)) : ℝ :=
  ((actualClosedOrbitPoints (K:=K) g c P).map (fun z => Real.log (graphDistanceToInfinity g z.1 z.2))).sum
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualOrbitInfinityFiniteLog (p : ℕ) (P : Ideal (CurveAffineIntegers g c)) : ℝ :=
  if hp : Nat.Prime p then
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    localActualOrbitInfinityLog (K:=PadicAlgCl p) P
  else 0
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualOrbitInfinityLog (P : Ideal (CurveAffineIntegers g c)) : ℝ :=
  localActualOrbitInfinityLog (K:=ℂ) P + ∑ᶠ p : ℕ, actualOrbitInfinityFiniteLog p P
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_orbit_infinity_finite_support (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P) :
    ∃ S : Finset ℕ,Function.support (fun p => actualOrbitInfinityFiniteLog p P)⊆↑S := by
  obtain ⟨S,hS⟩ := actual_infinity_graph_finite_support P hP
  refine ⟨S,fun p hp => ?_⟩
  by_contra hn
  apply hp
  change actualOrbitInfinityFiniteLog p P=0
  by_cases h : Nat.Prime p
  · letI : Fact p.Prime := ⟨h⟩
    rw [actualOrbitInfinityFiniteLog,dif_pos h]
    unfold localActualOrbitInfinityLog
    apply multiset_sum_map_zero_of_each
    intro a ha
    rw [hS p hn a ha,Real.log_one]
  · simp only [actualOrbitInfinityFiniteLog,dif_neg h]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem signed_actual_adelic_orbit_with_infinity_pair_sum (w₁ w₀ : CappedRationalSection g k c)
    (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P) (hw₁ : w₁.elt∉P) (hw₀ : w₀.elt∉P) :
    signedActualAdelicOrbitLog w₁ w₀ P =
      ((normalizedFactors w₁.ideal).map (actualAdelicAffinePrimePair P)).sum-
      ((normalizedFactors w₀.ideal).map (actualAdelicAffinePrimePair P)).sum-
      ((w₁.pad:ℝ)-(w₀.pad:ℝ))*actualOrbitInfinityLog P := by
  classical
  let A := normalizedFactors w₁.ideal
  let B := normalizedFactors w₀.ideal
  let T := A.toFinset∪B.toFinset
  let F := fun p Q => actualAffinePrimePairFinite p P Q
  obtain ⟨S₀,hS₀⟩ := signed_actual_finite_support w₁ w₀ P hP hw₁ hw₀
  have hQ (Q : Ideal (CurveAffineIntegers g c)) (hq : Q∈T) :
      ∃ S : Finset ℕ,Function.support (fun p => F p Q)⊆↑S := by
    rcases Finset.mem_union.mp hq with hq₁|hq₀
    · have h := Multiset.mem_toFinset.mp hq₁
      exact affine_prime_pair_finite_log_support P Q hP (prime_of_normalized_factor _ h)
        (source_prime_distinct_of_test_nonzero w₁ P hw₁ Q h)
    · have h := Multiset.mem_toFinset.mp hq₀
      exact affine_prime_pair_finite_log_support P Q hP (prime_of_normalized_factor _ h)
        (source_prime_distinct_of_test_nonzero w₀ P hw₀ Q h)
  let S' (q : Ideal (CurveAffineIntegers g c)) : Finset ℕ := if hq : q∈T then (hQ q hq).choose else ∅
  obtain ⟨SInf,hSInf⟩ := actual_orbit_infinity_finite_support P hP
  let S := (S₀∪T.biUnion S')∪SInf
  let w : ℝ := (w₁.pad:ℝ)-(w₀.pad:ℝ)
  have hS : Function.support (fun p => signedActualFiniteOrbitLog w₁ w₀ p P)⊆↑S :=
    fun p hp => Finset.mem_union_left _ (Finset.mem_union_left _ (hS₀ hp))
  have hSF (q : Ideal (CurveAffineIntegers g c)) (hq : q∈T) : Function.support (fun p => F p q)⊆↑S := by
    intro p hp
    have hh : p∈S' q := by
      simpa only [S',dif_pos hq] using Finset.mem_coe.mp ((hQ q hq).choose_spec hp)
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hq,hh⟩))
  have hInf : Function.support (fun p => actualOrbitInfinityFiniteLog p P)⊆↑S :=
    fun p hp => Finset.mem_union_right _ (hSInf hp)
  have hf (p : ℕ) : signedActualFiniteOrbitLog w₁ w₀ p P=(A.map (F p)).sum-(B.map (F p)).sum-
      w*actualOrbitInfinityFiniteLog p P := by
    by_cases hp : Nat.Prime p
    · letI : Fact p.Prime := ⟨hp⟩
      rw [signedActualFiniteOrbitLog_at_prime,
        signed_actual_local_orbit_with_infinity_pair_sum (K:=PadicAlgCl p) w₁ w₀ P]
      simp only [A,B,F,w,actualAffinePrimePairFinite,actualOrbitInfinityFiniteLog,dif_pos hp]
      all_goals rfl
    · have ha : (A.map (F p)).sum=0 := multiset_sum_map_zero_of_each _ _ (fun q _ => by
        simp only [F,actualAffinePrimePairFinite,dif_neg hp])
      have hb : (B.map (F p)).sum=0 := multiset_sum_map_zero_of_each _ _ (fun q _ => by
        simp only [F,actualAffinePrimePairFinite,dif_neg hp])
      simp only [ha,hb,signedActualFiniteOrbitLog,actualOrbitInfinityFiniteLog,dif_neg hp,mul_zero,sub_zero]
  rw [signed_actual_adelic_orbit_sum_eq_of_support w₁ w₀ P S hS,
    signed_actual_local_orbit_with_infinity_pair_sum w₁ w₀ P]
  simp only [hf,Finset.sum_sub_distrib,multiset_finite_prime_sum_comm,←Finset.mul_sum]
  have hAF :
      ((A.map (fun q => ∑ p∈S,F p q)).sum)=((A.map (fun q => ∑ᶠ p : ℕ,F p q)).sum) := by
    congr 1
    apply Multiset.map_congr rfl
    intro q hq
    exact (finsum_eq_sum_of_support_subset _ (hSF q (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hq)))).symm
  have hBF :
      ((B.map (fun q => ∑ p∈S,F p q)).sum)=((B.map (fun q => ∑ᶠ p : ℕ,F p q)).sum) := by
    congr 1
    apply Multiset.map_congr rfl
    intro q hq
    exact (finsum_eq_sum_of_support_subset _ (hSF q (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hq)))).symm
  rw [hAF,hBF]
  unfold actualAdelicAffinePrimePair
  simp only [Multiset.sum_map_add]
  rw [actualOrbitInfinityLog,finsum_eq_sum_of_support_subset _ hInf]
  change (A.map (localActualAffinePrimePair (K:=ℂ) P)).sum-
      (B.map (localActualAffinePrimePair (K:=ℂ) P)).sum-w*(localActualOrbitInfinityLog (K:=ℂ) P)+
      ((A.map (fun q => ∑ᶠ p : ℕ,F p q)).sum-(B.map (fun q => ∑ᶠ p : ℕ,F p q)).sum-
        w*∑ p∈S,actualOrbitInfinityFiniteLog p P) =
      ((A.map (localActualAffinePrimePair (K:=ℂ) P)).sum+(A.map (fun q => ∑ᶠ p : ℕ,F p q)).sum)-
      ((B.map (localActualAffinePrimePair (K:=ℂ) P)).sum+(B.map (fun q => ∑ᶠ p : ℕ,F p q)).sum)-
      w*(localActualOrbitInfinityLog (K:=ℂ) P+∑ p∈S,actualOrbitInfinityFiniteLog p P)
  ring
end DotFaltMumford
end

-- FaltActualTestDegreeBudget
section
open Polynomial IsDedekindDomain
open scoped BigOperators
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem test_degree_budget_for_presented_divisor (Z : ActualAffineDivisor g c) (N : ℕ)
    (hN : AffineDivisorPresentedBound g c Z N) :
    (∑ p∈Z.support, |(Z p:ℝ)| * (residueDegreeNat g c p:ℝ))≤(N:ℝ) := by
  obtain ⟨I,J,_,_,hIJ,hZ⟩ := hN
  let A := affineDivisorOfIdeal g c I
  let B := affineDivisorOfIdeal g c J
  have hPosA p : 0≤A p := affine_ideal_divisor_nonnegative g c I p
  have hPosB p : 0≤B p := affine_ideal_divisor_nonnegative g c J p
  have hA p : (A p:ℝ)=((A p).toNat:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (hPosA p)).symm
  have hB p : (B p:ℝ)=((B p).toNat:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (hPosB p)).symm
  let d := fun p : (HeightOneSpectrum (CurveAffineIntegers g c)) => residueDegreeNat g c p
  have hAbs (p : (HeightOneSpectrum (CurveAffineIntegers g c))) : |(Z p:ℝ)|≤((A p).toNat:ℝ)+((B p).toNat:ℝ) := by
    change Z=A-B at hZ
    rw [hZ,Finsupp.sub_apply,Int.cast_sub,hA,hB]
    have ha : 0≤((A p).toNat:ℝ) := by positivity
    have hb : 0≤((B p).toNat:ℝ) := by positivity
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hdI := affine_ideal_degree_sum_on_subset g c I Z.support
  have hdJ := affine_ideal_degree_sum_on_subset g c J Z.support
  calc
    _ ≤ ∑ p∈Z.support,(((A p).toNat:ℝ)+((B p).toNat:ℝ))*(d p:ℝ) :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hAbs p) (by positivity)
    _ = ((∑ p∈Z.support,d p*(A p).toNat : ℕ):ℝ)+
        ((∑ p∈Z.support,d p*(B p).toNat : ℕ):ℝ) := by
      push_cast
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ (N:ℝ) := by
      change (∑ p∈Z.support,d p*(A p).toNat)≤_ at hdI
      change (∑ p∈Z.support,d p*(B p).toNat)≤_ at hdJ
      exact_mod_cast (Nat.add_le_add hdI hdJ).trans hIJ
end DotFaltMumford
end

-- FaltRawPairAffineIdealSum
section
open UniqueFactorizationMonoid IsDedekindDomain
open scoped BigOperators
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1350000 in
set_option synthInstance.maxHeartbeats 220000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1350000 in
set_option synthInstance.maxHeartbeats 220000 in
theorem finset_multiset_sum_comm_real {X Y : Type*} (T : Multiset X) (S : Finset Y) (F : Y → X → ℝ) :
    (∑ p∈S,(T.map (F p)).sum)=
    (T.map (fun x => ∑ p∈S,F p x)).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons x T ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    rw [Finset.sum_add_distrib,ih]
set_option maxHeartbeats 1350000 in
set_option synthInstance.maxHeartbeats 220000 in
theorem raw_pair_affine_ideal_source_as_sum (I : Ideal (CurveAffineIntegers g c)) (Z : ActualAffineDivisor g c) :
    rawAdelicAffineDivisorPair g c (affineDivisorOfIdeal g c I) Z =
      ∑ p∈Z.support,(Z p:ℝ)*((normalizedFactors I).map (actualAdelicAffinePrimePair p.asIdeal)).sum := by
  let L := rawAdelicAffineDivisorPair g c
  let EV : (ActualAffineDivisor g c →+ ℝ) →+ ℝ :=
    ⟨⟨fun F => F Z,rfl⟩,fun _ _ => rfl⟩
  let T := normalizedFactors I
  change EV (L ((T.map (affinePrimeDivisor g c)).sum))=_
  rw [map_multiset_sum,Multiset.map_map,map_multiset_sum,Multiset.map_map]
  have hm (q : Ideal (CurveAffineIntegers g c)) (hq : q∈T) :
      EV (L (affinePrimeDivisor g c q)) =
        ∑ p∈Z.support,(Z p:ℝ)*actualAdelicAffinePrimePair p.asIdeal q := by
    have hp : Prime q := prime_of_normalized_factor _ hq
    let v : (HeightOneSpectrum (CurveAffineIntegers g c)) := ⟨q,Ideal.isPrime_iff_bot_or_prime.mpr (Or.inr hp),hp.ne_zero⟩
    unfold affinePrimeDivisor
    rw [dif_pos hp]
    change (finsuppBilinearKernel (fun p q : (HeightOneSpectrum (CurveAffineIntegers g c)) => actualAdelicAffinePrimePair p.asIdeal q.asIdeal)
      (Finsupp.single v 1)) Z=_
    unfold finsuppBilinearKernel
    rw [Finsupp.liftAddHom_apply_single]
    simp only [intZsmulHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,one_zsmul]
    rw [Finsupp.liftAddHom_apply,Finsupp.sum]
    simp only [intZsmulHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,zsmul_eq_mul]
    apply Finset.sum_congr rfl
    intro p hp'
    change (Z p:ℝ)*actualAdelicAffinePrimePair q p.asIdeal =
      (Z p:ℝ)*actualAdelicAffinePrimePair p.asIdeal q
    rw [actual_adelic_affine_prime_pair_comm q]
  simp only [Function.comp_apply]
  rw [show ((T.map (fun q => EV (L (affinePrimeDivisor g c q)))).sum)=
      (T.map (fun q => ∑ p∈Z.support,(Z p:ℝ)*actualAdelicAffinePrimePair p.asIdeal q)).sum by
        congr 1
        exact Multiset.map_congr rfl hm]
  rw [←finset_multiset_sum_comm_real T Z.support
    (fun p q => (Z p:ℝ)*actualAdelicAffinePrimePair p.asIdeal q)]
  apply Finset.sum_congr rfl
  intro p _
  have h (T' : Multiset (Ideal (CurveAffineIntegers g c))) :
      (T'.map (fun q => (Z p:ℝ)*actualAdelicAffinePrimePair p.asIdeal q)).sum =
        (Z p:ℝ)*(T'.map (actualAdelicAffinePrimePair p.asIdeal)).sum := by
    induction T' using Multiset.induction_on with
    | empty => simp
    | cons q T' ih => rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,ih,mul_add]
  exact h T
end DotFaltMumford
end

-- FaltPrincipalRawPairOrbitBridge
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped BigOperators
namespace DotFaltMumford
variable {g k : ℕ} [Fact (Odd (2*g+1))] {c : ℚ} [Fact (c≠0)]
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem principal_raw_pair_eq_weighted_orbit_log
    (w₁ w₀ : CappedRationalSection g k c) (hpad : w₁.pad=w₀.pad)
    (Z : ActualAffineDivisor g c)
    (hDisj : ∀ p∈Z.support,w₁.elt∉p.asIdeal ∧ w₀.elt∉p.asIdeal) :
    rawAdelicAffineDivisorPair g c (actualAffinePrincipalDivisor g c w₁.elt w₀.elt) Z =
      ∑ p∈Z.support,(Z p:ℝ)*signedActualAdelicOrbitLog w₁ w₀ p.asIdeal := by
  let L := rawAdelicAffineDivisorPair g c
  change L (affineDivisorOfIdeal g c w₁.ideal-affineDivisorOfIdeal g c w₀.ideal) Z=_
  rw [map_sub,AddMonoidHom.sub_apply]
  change (rawAdelicAffineDivisorPair g c (affineDivisorOfIdeal g c w₁.ideal) Z)-
    (rawAdelicAffineDivisorPair g c (affineDivisorOfIdeal g c w₀.ideal) Z)=_
  rw [raw_pair_affine_ideal_source_as_sum,raw_pair_affine_ideal_source_as_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [←mul_sub,signed_actual_adelic_orbit_is_affine_pair_sum w₁ w₀ hpad p.asIdeal p.prime
    (hDisj p hp).1 (hDisj p hp).2]
end DotFaltMumford
end

-- FaltActualRawPairPrincipalControl
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped BigOperators
namespace DotFaltMumford
open DotFaltGraphHomogenize
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 300000 in
local instance : IsDedekindDomain (CurveAffineIntegers g (c:ℚ)) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) (c:ℚ)
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 300000 in
def actualPrimeEmbedding : (HeightOneSpectrum (CurveAffineIntegers g (c:ℚ))) ↪ ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P}) where
  toFun p := ⟨p.asIdeal,p.prime⟩
  inj' := fun _ _ h => HeightOneSpectrum.ext (congrArg Subtype.val h)
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 300000 in
def actualVofPrime (p : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})) : (HeightOneSpectrum (CurveAffineIntegers g (c:ℚ))) :=
  ⟨p.val,Ideal.isPrime_iff_bot_or_prime.mpr (Or.inr p.property),p.property.ne_zero⟩
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem actualVofPrime_embedding (p : (HeightOneSpectrum (CurveAffineIntegers g (c:ℚ)))) : actualVofPrime g c (actualPrimeEmbedding g c p)=p :=
  HeightOneSpectrum.ext rfl
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem actual_raw_pair_uniform_principal_control (hg : 0<g) (m : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ A B Z : ActualDegreeZeroAffineDivisor g (c:ℚ),
      AffineDivisorPresentedBound g (c:ℚ) A.val m →
      AffineDivisorPresentedBound g (c:ℚ) B.val m →
      AffineDivisorPresentedBound g (c:ℚ) Z.val m →
      affineDivisorClass g (c:ℚ) A.val=affineDivisorClass g (c:ℚ) B.val →
      Disjoint A.val.support Z.val.support → Disjoint B.val.support Z.val.support →
      |rawAdelicAffineDivisorPair g (c:ℚ) A.val Z.val-
        rawAdelicAffineDivisorPair g (c:ℚ) B.val Z.val|≤C := by
  classical
  let k := 5*m+(2*g+1)
  obtain ⟨C,hC,hBound⟩ := actual_bounded_cap_principal_graph_defect g k c hg (by dsimp [k]; omega)
  refine ⟨(m:ℝ)*C,mul_nonneg (by positivity) hC,?_⟩
  intro A B Z hA hB hZ hclass hAZ hBZ
  by_cases hZ0 : Z.val=0
  · simp [hZ0,mul_nonneg (show 0≤(m:ℝ) by positivity) hC]
  obtain ⟨I,J,hI,hJ,hIJ,hA'⟩ := hA
  obtain ⟨P,Q,hP,hQ,hPQ,hB'⟩ := hB
  have hZkeep := hZ
  obtain ⟨U,W,_,_,hUW,hZ'⟩ := hZ
  let D := affineDivisorOfIdeal g (c:ℚ)
  let L := rawAdelicAffineDivisorPair g (c:ℚ)
  have hclass' := hclass
  rw [hA',hB'] at hclass'
  obtain ⟨a₀,b₀,ha₀,hb₀,hPrin⟩ := affine_divisor_difference_of_equal_class_principal g (c:ℚ)
    I J P Q hI hJ hP hQ hclass'
  have hD : actualAffinePrincipalDivisor g (c:ℚ) a₀ b₀=D (I*Q)-D (J*P) := by
    change (D I-D J)-(D P-D Q)=_ at hPrin
    rw [actualAffinePrincipalDivisor,←hPrin,show D (I*Q)=D I+D Q from affine_divisor_of_ideal_mul g (c:ℚ) I Q hI hQ,
      show D (J*P)=D J+D P from affine_divisor_of_ideal_mul g (c:ℚ) J P hJ hP]
    abel
  have hSup : Z.val.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hZ0 (Finsupp.support_eq_empty.mp h))
  have hDir : ∀ p∈Z.val.support, actualAffinePrincipalDivisor g (c:ℚ) a₀ b₀ p=0 := by
    intro p hp
    have ha : A.val p=0 := Finsupp.notMem_support_iff.mp (fun ha => (Finset.disjoint_left.mp hAZ ha hp))
    have hb : B.val p=0 := Finsupp.notMem_support_iff.mp (fun hb => (Finset.disjoint_left.mp hBZ hb hp))
    have he : actualAffinePrincipalDivisor g (c:ℚ) a₀ b₀=A.val-B.val := by rw [actualAffinePrincipalDivisor,hA',hB',hPrin]
    rw [he,Finsupp.sub_apply,ha,hb,sub_zero]
  have he : actualAffinePrincipalDivisor g (c:ℚ) a₀ b₀=A.val-B.val := by rw [actualAffinePrincipalDivisor,hA',hB',hPrin]
  have hDeg : affineDivisorDegree g (c:ℚ) (actualAffinePrincipalDivisor g (c:ℚ) a₀ b₀)=0 := by
    rw [he,map_sub]
    exact sub_eq_zero.mpr ((show affineDivisorDegree g (c:ℚ) A.val=0 from A.property).trans
      (show affineDivisorDegree g (c:ℚ) B.val=0 from B.property).symm)
  have hBudget : actualAffineIdealDegree g (c:ℚ) (I*Q)+2*actualAffineIdealDegree g (c:ℚ) (J*P)+
      actualAffineIdealDegree g (c:ℚ) U+actualAffineIdealDegree g (c:ℚ) W≤5*m := by
    rw [actual_affine_ideal_degree_mul g (c:ℚ) _ _ hI hQ,actual_affine_ideal_degree_mul g (c:ℚ) _ _ hJ hP]
    omega
  obtain ⟨w₁,w₀,hw,hwT,hwpad⟩ := bounded_actual_principal_pair_for_test
    g k (c:ℚ) (I*Q) (J*P) U W a₀ b₀ ha₀ hb₀ hD hDeg Z.val.support hSup
    (fun p hp => by rw [←hZ']; exact Finsupp.mem_support_iff.mp hp) hDir (5*m) hBudget le_rfl
  have hMain : L A.val Z.val-L B.val Z.val =
      ∑ p∈Z.val.support,(Z.val p:ℝ)*signedActualAdelicOrbitLog w₁ w₀ p.asIdeal := by
    have h := principal_raw_pair_eq_weighted_orbit_log w₁ w₀ hwpad Z.val hwT
    rw [hw,he] at h
    simpa only [L,map_sub,AddMonoidHom.sub_apply] using h
  let emb := actualPrimeEmbedding g c
  let T := Z.val.support.map emb
  let coef : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})→ℝ := fun p => Z.val (actualVofPrime g c p)
  have hNon₁ (p : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})) (hp : p∈T) : w₁.elt∉p.val := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    exact (hwT q hq).1
  have hNon₀ (p : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})) (hp : p∈T) : w₀.elt∉p.val := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    exact (hwT q hq).2
  have hDegTest : (∑ q∈T,coef q*actualClosedPrimeDegree g c q)=0 := by
    have hh : affineDivisorDegree g (c:ℚ) Z.val=0 := Z.property
    rw [affine_divisor_degree_as_sum] at hh
    unfold T
    rw [Finset.sum_map]
    simp only [coef,emb,actualVofPrime_embedding,actualClosedPrimeDegree,actualPrimeEmbedding,
      Function.Embedding.coeFn_mk]
    exact_mod_cast hh
  have hSize : (∑ q∈T,|coef q| * actualClosedPrimeDegree g c q)≤(m:ℝ) := by
    unfold T
    rw [Finset.sum_map]
    simp only [coef,emb,actualVofPrime_embedding]
    exact
      test_degree_budget_for_presented_divisor g (c:ℚ) Z.val m hZkeep
  have hF := hBound w₁ w₀ T coef m hNon₁ hNon₀ hDegTest (by positivity) hSize
  unfold T at hF
  rw [Finset.sum_map] at hF
  simp only [coef,emb,actualVofPrime_embedding] at hF
  change |∑ p∈Z.val.support,(Z.val p:ℝ)*signedActualAdelicOrbitLog w₁ w₀ p.asIdeal|≤(m:ℝ)*C at hF
  rw [←hMain] at hF
  exact hF
end DotFaltMumford
end
