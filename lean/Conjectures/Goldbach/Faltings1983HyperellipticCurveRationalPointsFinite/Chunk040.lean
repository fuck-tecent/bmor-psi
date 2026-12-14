import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk039

-- FaltFixedSectionRawPairInfinityComparison
section
open UniqueFactorizationMonoid IsDedekindDomain
open scoped BigOperators
namespace DotFaltMumford
variable (g k : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1600000 in
local instance : IsDedekindDomain (CurveAffineIntegers g (c:ℚ)) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) (c:ℚ)
set_option maxHeartbeats 1600000 in
noncomputable def actualDivisorInfinityLog (Z : (ActualAffineDivisor g (c:ℚ))) : ℝ :=
  Z.sum fun p n => (n:ℝ)*actualOrbitInfinityLog p.asIdeal
set_option maxHeartbeats 1600000 in
theorem actual_fixed_section_raw_pair_infinity_comparison (hg : 0<g) (hk : g+1≤k)
    (w₁ w₀ : CappedRationalSection g k (c:ℚ)) (q : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P}))
    (hq₁ : w₁.elt∉q.val) (hq₀ : w₀.elt∉q.val)
    (hq : 0<actualClosedPrimeDegree g c q) :
    ∃ C : ℝ,0≤C ∧ ∀ (Z : (ActualAffineDivisor g (c:ℚ))) (m : ℕ), AffineDivisorPresentedBound g (c:ℚ) Z m →
      (∀ p∈Z.support,w₁.elt∉p.asIdeal ∧ w₀.elt∉p.asIdeal) →
      |rawAdelicAffineDivisorPair g (c:ℚ) (actualAffinePrincipalDivisor g (c:ℚ) w₁.elt w₀.elt) Z -
       ((w₁.pad:ℝ)-(w₀.pad:ℝ))*actualDivisorInfinityLog g c Z|≤(m:ℝ)*C := by
  classical
  obtain ⟨C,hC,hbound⟩ := actual_section_signed_height_bounded_by_anchor g k c hg hk w₁ w₀ q hq₁ hq₀ hq
  refine ⟨C,hC,?_⟩
  intro Z m hZ hT
  let v : ℝ := (w₁.pad:ℝ)-(w₀.pad:ℝ)
  let S (p : HeightOneSpectrum (CurveAffineIntegers g (c:ℚ))) := signedActualAdelicOrbitLog w₁ w₀ p.asIdeal
  have hEq : rawAdelicAffineDivisorPair g (c:ℚ) (actualAffinePrincipalDivisor g (c:ℚ) w₁.elt w₀.elt) Z -
       v*actualDivisorInfinityLog g c Z= ∑ p∈Z.support,(Z p:ℝ)*S p := by
    change rawAdelicAffineDivisorPair g (c:ℚ)
      (affineDivisorOfIdeal g (c:ℚ) w₁.ideal-affineDivisorOfIdeal g (c:ℚ) w₀.ideal) Z - _ = _
    rw [map_sub,AddMonoidHom.sub_apply,raw_pair_affine_ideal_source_as_sum,
      raw_pair_affine_ideal_source_as_sum,actualDivisorInfinityLog,Finsupp.sum,Finset.mul_sum,
      ←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [show S p=_ from signed_actual_adelic_orbit_with_infinity_pair_sum w₁ w₀ p.asIdeal
      p.prime (hT p hp).1 (hT p hp).2]
    dsimp only [v]
    ring
  rw [hEq]
  calc
    |∑ p∈Z.support,(Z p:ℝ)*S p| ≤ ∑ p∈Z.support, |(Z p:ℝ)*S p| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p∈Z.support, (|(Z p:ℝ)| *(residueDegreeNat g (c:ℚ) p:ℝ))*C := by
      apply Finset.sum_le_sum
      intro p hp
      rw [abs_mul,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact hbound (actualPrimeEmbedding g c p) (hT p hp).1 (hT p hp).2 (by
        change 0≤(residueDegreeNat g (c:ℚ) p:ℝ)
        positivity)
    _ = (∑ p∈Z.support,|(Z p:ℝ)| *(residueDegreeNat g (c:ℚ) p:ℝ))*C := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (test_degree_budget_for_presented_divisor g (c:ℚ) Z m hZ) hC
end DotFaltMumford
end

-- FaltInfinityReplacementCappedPair
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltIncidence
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1500000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1500000 in
theorem actual_infinity_replacement_as_capped_pair (a b t : ℚ) (ht : b+t≠0) :
    ∃ w₁ w₀ : CappedRationalSection g (2*g+1) c,
      w₁.elt=actualYMove g c b*actualYMove g c t ∧
      w₀.elt=(actualXMove g c a)^g*actualYMove g c t ∧
      w₁.pad=0 ∧ w₀.pad=1 ∧
      actualAffinePrincipalDivisor g c w₁.elt w₀.elt=actualInfinityReplacement g c a b := by
  let u : ℚ[X] := X-C a
  let A := actualYMove g c b
  let B := (actualXMove g c a)^g
  let Y := actualYMove g c t
  have hA : A≠0 := actual_y_move_ne_zero g c b
  have hB : B≠0 := pow_ne_zero _ (actual_x_move_ne_zero g c a)
  have hY : Y≠0 := actual_y_move_ne_zero g c t
  have hArep : (quadraticAffineIntegralEquiv g c (Fact.out : c≠0)) ⟨-C b,1⟩=A := by
    simpa only [A,actualYMove,map_one,one_mul] using
      quadraticAffineIntegralEquiv_pair g c (Fact.out : c≠0) (-C b) 1
  have hBrep : (quadraticAffineIntegralEquiv g c (Fact.out : c≠0)) ⟨u^g,0⟩=B := by
    simpa only [u,B,actualXMove,map_pow,map_zero,zero_mul,add_zero] using
      quadraticAffineIntegralEquiv_pair g c (Fact.out : c≠0) (u^g) 0
  have hImA : (((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm (A*Y)).im≠0 := by
    rw [show (((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm (A*Y)).im=(((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm A).re-C t*(((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm A).im from
      actual_y_move_shift_ordinate g c t A,←hArep,RingEquiv.symm_apply_apply]
    change -C b-C t*1≠0
    rw [mul_one,sub_eq_add_neg,←neg_add,←map_add]
    exact neg_ne_zero.mpr (Polynomial.C_ne_zero.mpr ht)
  have hImB : (((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm (B*Y)).im≠0 := by
    rw [show (((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm (B*Y)).im=(((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm B).re-C t*(((quadraticAffineIntegralEquiv g c (Fact.out : c≠0))).symm B).im from
      actual_y_move_shift_ordinate g c t B,←hBrep,RingEquiv.symm_apply_apply]
    change u^g-C t*0≠0
    rw [mul_zero,sub_zero]
    exact pow_ne_zero _ (monic_X_sub_C a).ne_zero
  have hdegA : (actualSectionNorm g c (Fact.out : c≠0) (A*Y)).natDegree=2*(2*g+1) := by
    rw [show (actualSectionNorm g c (Fact.out : c≠0) (A*Y)).natDegree=
      (actualSectionNorm g c (Fact.out : c≠0) A).natDegree+(2*g+1) from
      actual_y_move_shift_norm_degree g c t A hA,show
      (actualSectionNorm g c (Fact.out : c≠0) A).natDegree=2*g+1 from actual_y_move_norm_degree g c b]
    omega
  have hdegBP (n : ℕ) :
      (actualSectionNorm g c (Fact.out : c≠0) ((actualXMove g c a)^n)).natDegree=2*n := by
    induction n with
    | zero => simp [actualSectionNorm]
    | succ n ih =>
      rw [pow_succ,actual_section_norm_degree_mul g c (Fact.out : c≠0) _ _
        (pow_ne_zero _ (actual_x_move_ne_zero g c a)) (actual_x_move_ne_zero g c a),ih,
        actual_x_move_norm_degree]
      omega
  have hdegB : (actualSectionNorm g c (Fact.out : c≠0) (B*Y)).natDegree=2*g+(2*g+1) := by
    rw [show (actualSectionNorm g c (Fact.out : c≠0) (B*Y)).natDegree=
      (actualSectionNorm g c (Fact.out : c≠0) B).natDegree+(2*g+1) from
      actual_y_move_shift_norm_degree g c t B hB,show
      (actualSectionNorm g c (Fact.out : c≠0) B).natDegree=2*g from hdegBP g]
  obtain ⟨w₁,e₁,p₁⟩ := capped_rational_section_exists_from_norm_bound g (2*g+1) c
    (A*Y) (by omega) hImA
  obtain ⟨w₀,e₀,p₀⟩ := capped_rational_section_exists_from_norm_bound g (2*g+1) c
    (B*Y) (by omega) hImB
  refine ⟨w₁,w₀,e₁,e₀,by omega,by omega,?_⟩
  let I (x : (CurveAffineIntegers g c)) := Ideal.span {x}
  let d := affineDivisorOfIdeal g c
  have hmul (x y : (CurveAffineIntegers g c)) (hx : x≠0) (hy : y≠0) : d (I (x*y))=d (I x)+d (I y) := by
    rw [show I (x*y)=I x*I y from (Ideal.span_singleton_mul_span_singleton _ _).symm]
    exact affine_divisor_of_ideal_mul g c _ _ (by simpa [I] using hx) (by simpa [I] using hy)
  have hpow (n : ℕ) : d (I ((actualXMove g c a)^n))=n • d (I (actualXMove g c a)) := by
    induction n with
    | zero =>
      have hOne : I 1=(1:Ideal (CurveAffineIntegers g c)) := by simp [I,Ideal.one_eq_top]
      rw [pow_zero,hOne,zero_nsmul]
      simp only [d,affineDivisorOfIdeal,normalizedFactors_one,Multiset.map_zero,Multiset.sum_zero]
    | succ n ih =>
      rw [pow_succ,hmul _ _ (pow_ne_zero _ (actual_x_move_ne_zero g c a))
        (actual_x_move_ne_zero g c a),ih,succ_nsmul]
  rw [e₁,e₀]
  change d (I (A*Y))-d (I (B*Y))=d (I A)-g • d (I (actualXMove g c a))
  rw [hmul A Y hA hY,hmul B Y hB hY,show d (I B)=g • d (I (actualXMove g c a)) from hpow g]
  abel
end DotFaltMumford
end

-- FaltActualSectionAnchorExistence
section
open UniqueFactorizationMonoid IsDedekindDomain
namespace DotFaltMumford
variable (g k : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1600000 in
local instance : IsDedekindDomain (CurveAffineIntegers g (c:ℚ)) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) (c:ℚ)
set_option maxHeartbeats 1600000 in
theorem exists_actual_section_anchor (w₁ w₀ : CappedRationalSection g k (c:ℚ)) :
    ∃ q : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P}), w₁.elt∉q.val ∧ w₀.elt∉q.val ∧ 0<actualClosedPrimeDegree g c q := by
  classical
  let T := (affineDivisorOfIdeal g (c:ℚ) w₁.ideal).support ∪
    (affineDivisorOfIdeal g (c:ℚ) w₀.ideal).support
  obtain ⟨a,_,ha,_⟩ := exists_infinity_move_parameters_off_actual_support g (c:ℚ) T
  let x := actualXMove g (c:ℚ) a
  let I : Ideal (CurveAffineIntegers g (c:ℚ)) := Ideal.span {x}
  have hdeg : actualAffineIdealDegree g (c:ℚ) I=2 :=
    (affine_degree_span_eq_norm g (c:ℚ) x (actual_x_move_ne_zero g (c:ℚ) a)).trans
      (actual_x_move_norm_degree g (c:ℚ) a)
  let L := normalizedFactors I
  have hpos : 0<(L.map (fun P : Ideal (CurveAffineIntegers g (c:ℚ)) => Module.finrank ℚ ((CurveAffineIntegers g (c:ℚ)) ⧸ P))).sum := by
    change 0<actualAffineIdealDegree g (c:ℚ) I
    omega
  have hq : ∃ q∈L,0<Module.finrank ℚ ((CurveAffineIntegers g (c:ℚ)) ⧸ q) := by
    by_contra! hn
    have hh : ∀ q∈L,Module.finrank ℚ ((CurveAffineIntegers g (c:ℚ)) ⧸ q)=0 := fun q hq => Nat.eq_zero_of_le_zero (hn q hq)
    have hzero : (L.map (fun P : Ideal (CurveAffineIntegers g (c:ℚ)) => Module.finrank ℚ ((CurveAffineIntegers g (c:ℚ)) ⧸ P))).sum=0 := by
      rw [show L.map (fun P : Ideal (CurveAffineIntegers g (c:ℚ)) => Module.finrank ℚ ((CurveAffineIntegers g (c:ℚ)) ⧸ P))=L.map (fun _ => 0)
        from Multiset.map_congr rfl hh]
      simp
    omega
  obtain ⟨q,hq,hd⟩ := hq
  have hprime := prime_of_normalized_factor _ hq
  let v : (HeightOneSpectrum (CurveAffineIntegers g (c:ℚ))) := ⟨q,Ideal.isPrime_iff_bot_or_prime.mpr (Or.inr hprime),hprime.ne_zero⟩
  have hx : x∈v.asIdeal := Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hq)
    (Ideal.mem_span_singleton_self x)
  have hv : v∉T := fun hv => ha v hv hx
  have hn (w : CappedRationalSection g k (c:ℚ)) :
      v∉(affineDivisorOfIdeal g (c:ℚ) w.ideal).support → w.elt∉v.asIdeal := by
    intro h
    apply (affine_span_divisor_coeff_zero_iff g (c:ℚ) v w.elt ?_).mp
      (Finsupp.notMem_support_iff.mp h)
    intro he
    have hI := rational_full_section_ideal_ne_bot g (c:ℚ) w.D w.A w.B w.hnD w.hnB
    exact hI (Ideal.span_singleton_eq_bot.mpr he)
  exact ⟨⟨q,hprime⟩,hn w₁ (fun hm => hv (Finset.mem_union_left _ hm)),
    hn w₀ (fun hm => hv (Finset.mem_union_right _ hm)),by change (0:ℝ)<(Module.finrank ℚ ((CurveAffineIntegers g (c:ℚ)) ⧸ q):ℝ); exact_mod_cast hd⟩
end DotFaltMumford
end

-- FaltActualInfinityReplacementComparison
section
open IsDedekindDomain
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1100000 in
local instance : IsDedekindDomain (CurveAffineIntegers g (c:ℚ)) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) (c:ℚ)
set_option maxHeartbeats 1100000 in
theorem actual_infinity_replacement_raw_comparison (hg : 0<g) (a b t : ℚ) (ht : b+t≠0) :
    ∃ C : ℝ,0≤C ∧ ∀ (Z : (ActualAffineDivisor g (c:ℚ))) (m : ℕ), AffineDivisorPresentedBound g (c:ℚ) Z m →
      (∀ p∈Z.support,actualXMove g (c:ℚ) a∉p.asIdeal ∧
        actualYMove g (c:ℚ) b∉p.asIdeal ∧ actualYMove g (c:ℚ) t∉p.asIdeal) →
      |rawAdelicAffineDivisorPair g (c:ℚ) (actualInfinityReplacement g (c:ℚ) a b) Z +
        actualDivisorInfinityLog g c Z|≤(m:ℝ)*C := by
  obtain ⟨w₁,w₀,e₁,e₀,p₁,p₀,hp⟩ := actual_infinity_replacement_as_capped_pair g (c:ℚ) a b t ht
  obtain ⟨q,hq₁,hq₀,hq⟩ := exists_actual_section_anchor g (2*g+1) c w₁ w₀
  obtain ⟨C,hC,hCmp⟩ := actual_fixed_section_raw_pair_infinity_comparison g (2*g+1) c hg (by omega)
    w₁ w₀ q hq₁ hq₀ hq
  refine ⟨C,hC,?_⟩
  intro Z m hZ hT
  have hDisj : ∀ p∈Z.support,w₁.elt∉p.asIdeal ∧ w₀.elt∉p.asIdeal := by
    intro p hP
    obtain ⟨ha,hb,ht'⟩ := hT p hP
    rw [e₁,e₀]
    refine ⟨fun h => (p.isPrime.mem_or_mem h).elim hb ht',fun h => ?_⟩
    rcases p.isPrime.mem_or_mem h with h | h
    · exact ha (p.isPrime.mem_of_pow_mem _ h)
    · exact ht' h
  have h := hCmp Z m hZ hDisj
  simpa only [hp,p₁,p₀,Nat.cast_zero,Nat.cast_one,zero_sub,neg_one_mul,sub_neg_eq_add] using h
end DotFaltMumford
end

-- FaltActualRawPairCentering
section
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1400000 in
theorem actual_raw_pair_centering_lower_bound
    (A B U V : (ActualAffineDivisor g (c:ℚ))) (r : ℕ) (C₁ C₂ C₃ : ℝ)
    (hu : |rawAdelicAffineDivisorPair g (c:ℚ) U B+actualDivisorInfinityLog g c B|≤C₁)
    (hv : |rawAdelicAffineDivisorPair g (c:ℚ) V A+actualDivisorInfinityLog g c A|≤C₂)
    (huv : -C₃≤rawAdelicAffineDivisorPair g (c:ℚ) U V) :
    rawAdelicAffineDivisorPair g (c:ℚ) A B+
      (r:ℝ)*(actualDivisorInfinityLog g c A+actualDivisorInfinityLog g c B)-
      (r:ℝ)*(C₁+C₂)-(r:ℝ)^2*C₃≤
        rawAdelicAffineDivisorPair g (c:ℚ) (A-r • U) (B-r • V) := by
  let P := rawAdelicAffineDivisorPair g (c:ℚ)
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hu).2 (show 0≤(r:ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hv).2 (show 0≤(r:ℝ) by positivity)
  have h₃ := mul_le_mul_of_nonneg_left huv (sq_nonneg (r:ℝ))
  have he : P (A-r • U) (B-r • V)=P A B-(r:ℝ)*P A V-(r:ℝ)*P U B+(r:ℝ)^2*P U V := by
    simp only [map_sub,map_nsmul,AddMonoidHom.sub_apply,AddMonoidHom.nsmul_apply,nsmul_eq_mul]
    ring
  rw [he,show P A V=P V A from raw_adelic_affine_divisor_pair_comm g (c:ℚ) A V]
  dsimp only [P]
  nlinarith only [h₁,h₂,h₃]
end DotFaltMumford
end

-- FaltLocalGraphUniformUpperBound
section
namespace DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem power_ordinate_norm_bound (g : ℕ) (x y : K) (L : ℝ) (hL : 1≤L)
    (hy : ‖y‖≤L*(max 1 ‖x‖)^(g+1)) (i : WedgeCoords g) :
    ‖powOrdinate g x y i‖≤L*(max 1 ‖x‖)^(g+1) := by
  cases i with
  | inr i => exact hy
  | inl i =>
    rw [show powOrdinate g x y (Sum.inl i)=x^i.val from rfl,norm_pow]
    have hM : 1≤max 1 ‖x‖ := le_max_left _ _
    exact ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right (1:ℝ) ‖x‖) _).trans
      (pow_le_pow_right₀ hM (Nat.le_of_lt_succ i.isLt))).trans
        (le_mul_of_one_le_left (by positivity) hL)
theorem arch_ordinate_uniform_bound (g : ℕ) (c x y : K) (hxy : y^2=x^(2*g+1)+c) :
    ‖y‖≤(1+‖c‖)*(max 1 ‖x‖)^(g+1) := by
  let M := max 1 ‖x‖
  let L := 1+‖c‖
  have hm : 1≤M := le_max_left _ _
  have hl : 1≤L := by dsimp [L]; linarith only [norm_nonneg c]
  have h : ‖y‖^2≤‖x‖^(2*g+1)+‖c‖ := by
    simpa only [←norm_pow,hxy] using norm_add_le (x^(2*g+1)) c
  have hxp : ‖x‖^(2*g+1)≤M^((g+1)*2) := by
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right (1:ℝ) ‖x‖) _).trans
      (pow_le_pow_right₀ hm (by omega))
  have hmp : 1≤M^((g+1)*2) := one_le_pow₀ hm
  have hlp : L≤L^2 := by nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) (show 0≤L by linarith)]
  have hlarge : ‖y‖^2≤(L*M^(g+1))^2 := calc
    _ ≤ M^((g+1)*2)+‖c‖ := h.trans (add_le_add_left hxp _)
    _ ≤ L*M^((g+1)*2) := by
      dsimp only [L]
      linarith only [mul_le_mul_of_nonneg_left hmp (norm_nonneg c)]
    _ ≤ L^2*M^((g+1)*2) := mul_le_mul_of_nonneg_right hlp (by positivity)
    _ = _ := by rw [pow_mul,mul_pow]
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity : 0≤L*M^(g+1)) hlarge
theorem nonarch_ordinate_uniform_bound (hna : ∀ x y : K, ‖x+y‖≤max ‖x‖ ‖y‖)
    (g : ℕ) (c x y : K) (hc : ‖c‖≤1) (hxy : y^2=x^(2*g+1)+c) :
    ‖y‖≤(max 1 ‖x‖)^(g+1) := by
  let M := max 1 ‖x‖
  have hm : 1≤M := le_max_left _ _
  have h : ‖y‖^2≤max (‖x‖^(2*g+1)) ‖c‖ := by
    simpa only [←norm_pow,hxy] using hna (x^(2*g+1)) c
  have hlarge : ‖y‖^2≤(M^(g+1))^2 := by
    rw [←pow_mul]
    apply h.trans
    apply max_le
    · exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right (1:ℝ) ‖x‖) _).trans
        (pow_le_pow_right₀ hm (by omega))
    · exact hc.trans (one_le_pow₀ hm)
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity : 0≤M^(g+1)) hlarge
theorem local_graph_distance_uniform_bound
    (w : ℝ) (hw : 0≤w) (htri : ∀ x y : K, ‖x-y‖≤w*max ‖x‖ ‖y‖)
    (g : ℕ) (x y z t : K) (L : ℝ) (hL : 1≤L)
    (hy : ‖y‖≤L*(max 1 ‖x‖)^(g+1)) (ht : ‖t‖≤L*(max 1 ‖z‖)^(g+1)) :
    localProjectiveGraphDistance g x y z t≤w*L^2 := by
  unfold localProjectiveGraphDistance
  apply (div_le_iff₀ (by positivity)).mpr
  apply Finset.sup'_le
  intro ij _
  have hprod (i j : WedgeCoords g) : ‖powOrdinate g x y i*powOrdinate g z t j‖ ≤
      (L*(max 1 ‖x‖)^(g+1))*(L*(max 1 ‖z‖)^(g+1)) := by
    rw [norm_mul]
    exact mul_le_mul (power_ordinate_norm_bound g x y L hL hy i)
      (power_ordinate_norm_bound g z t L hL ht j) (norm_nonneg _) (by positivity)
  exact (htri _ _).trans ((mul_le_mul_of_nonneg_left (max_le (hprod _ _) (hprod _ _)) hw).trans
    (by ring_nf; exact le_rfl))
end DotFaltActualTensorJet
end

-- FaltActualOrbitPairArchLower
section
open Polynomial UniqueFactorizationMonoid
open scoped Padic
namespace DotFaltMumford
open DotFaltActualTensorJet
variable {g : ℕ} [Fact (Odd (2*g+1))] {c : ℚ} [Fact (c≠0)]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_orbit_curve_eq {K : Type} [NormedField K] [CharZero K] [IsAlgClosed K]
    (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P) (z : K×K) (hz : z∈actualClosedOrbitPoints (K:=K) g c P) :
    z.2^2=z.1^(2*g+1)+(c:K) := by
  let C := actualOrbitChart g c P hP
  rw [actualClosedOrbitPoints_prime g c P hP] at hz
  obtain ⟨_,h,_⟩ := C.orbit K
  simpa only [eval_add,eval_pow,eval_X,eval_C] using h z hz
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_orbit_card_eq_finrank {K : Type} [NormedField K] [CharZero K] [IsAlgClosed K]
    (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P) :
    (actualClosedOrbitPoints (K:=K) g c P).card=Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ P) := by
  let C := actualOrbitChart g c P hP
  rw [actualClosedOrbitPoints_prime g c P hP]
  change (chartRootPoints (K:=K) C.r C.U C.V).card=_
  unfold chartRootPoints
  rw [Multiset.card_map,←(IsAlgClosed.splits (C.r.map (Rat.castHom K))).natDegree_eq_card_roots,natDegree_map,C.deg_eq]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem local_actual_pair_arch_lower (P Q : Ideal (CurveAffineIntegers g c)) (hP : Prime P) (hQ : Prime Q) :
    -Real.log (2*(1+‖(c:ℂ)‖)^2)*(Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ P):ℝ)*
       (Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ Q):ℝ) ≤ localActualAffinePrimePair (K:=ℂ) P Q := by
  classical
  let L := 1+‖(c:ℂ)‖
  let B := Real.log (2*L^2)
  have hL : 1≤L := by dsimp [L]; linarith only [norm_nonneg (c:ℂ)]
  have hB : 0≤B := Real.log_nonneg (by nlinarith only [(show 1≤L^2 from one_le_pow₀ hL)])
  have htri (x y : ℂ) : ‖x-y‖≤2*max ‖x‖ ‖y‖ :=
    (norm_sub_le x y).trans (by linarith only [le_max_left ‖x‖ ‖y‖,le_max_right ‖x‖ ‖y‖])
  let A := actualClosedOrbitPoints (K:=ℂ) g c P
  let T := actualClosedOrbitPoints (K:=ℂ) g c Q
  let f : (ℂ × ℂ) → (ℂ × ℂ) → ℝ := fun x y => -Real.log (localProjectiveGraphDistance g x.1 x.2 y.1 y.2)
  have hxy (x : ℂ × ℂ) (hxa : x∈A) (y : ℂ × ℂ) (hyt : y∈T) : -B≤f x y := by
    have h := local_graph_distance_uniform_bound 2 (by norm_num) htri g x.1 x.2 y.1 y.2 L hL
      (arch_ordinate_uniform_bound g (c:ℂ) x.1 x.2 (actual_orbit_curve_eq P hP x hxa))
      (arch_ordinate_uniform_bound g (c:ℂ) y.1 y.2 (actual_orbit_curve_eq Q hQ y hyt))
    dsimp only [f,B]
    by_cases hz : localProjectiveGraphDistance g x.1 x.2 y.1 y.2=0
    · rw [hz,Real.log_zero,neg_zero]
      exact neg_nonpos.mpr hB
    · have hp : 0<localProjectiveGraphDistance g x.1 x.2 y.1 y.2 := lt_of_le_of_ne (by
        unfold localProjectiveGraphDistance
        refine div_nonneg ?_ (by positivity)
        let F : WedgeCoords g × WedgeCoords g → ℝ := fun ij =>
          ‖powOrdinate g x.1 x.2 ij.1*powOrdinate g y.1 y.2 ij.2-
            powOrdinate g x.1 x.2 ij.2*powOrdinate g y.1 y.2 ij.1‖
        let j : WedgeCoords g × WedgeCoords g := (Sum.inr (),Sum.inr ())
        exact (show 0≤F j from norm_nonneg _).trans (Finset.le_sup' F (Finset.mem_univ j))) (Ne.symm hz)
      exact neg_le_neg (Real.log_le_log hp h)
  have hsum {α : Type} (M : Multiset α) (F : α → ℝ) (a : ℝ) (h : ∀ x∈M,a≤F x) :
      (M.card:ℝ)*a≤(M.map F).sum := by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons x M ih =>
      simp only [Multiset.card_cons,Nat.cast_add,Nat.cast_one,Multiset.map_cons,Multiset.sum_cons]
      linarith only [h x (by simp),ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))]
  have h := hsum A (fun x => (T.map (f x)).sum) ((T.card:ℝ)*(-B))
    (fun x hx => hsum T (f x) (-B) (fun y hy => hxy x hx y hy))
  change -B*(Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ P):ℝ)*(Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ Q):ℝ) ≤
    (A.map (fun x => (T.map (f x)).sum)).sum
  rw [←actual_orbit_card_eq_finrank (K:=ℂ) P hP,←actual_orbit_card_eq_finrank (K:=ℂ) Q hQ]
  exact (le_of_eq (by ring)).trans h
end DotFaltMumford
end

-- FaltDistanceToInfinityActualWedge
section
namespace DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
def infinityHomogeneousTuple (g : ℕ) (i : WedgeCoords g) : K :=
  if i = Sum.inl (⟨g+1,by omega⟩ : Fin (g+2)) then 1 else 0
theorem graphDistanceToInfinity_is_actual_wedge (g : ℕ) (x y : K) :
    IsNormedWedgeMax (normalizedLocalCurveTuple g x y) (infinityHomogeneousTuple g)
      (graphDistanceToInfinity g x y) := by
  classical
  let k : WedgeCoords g := Sum.inl ⟨g+1,by omega⟩
  let P := powOrdinate g x y
  let Q : WedgeCoords g → K := infinityHomogeneousTuple g
  let R := max 1 ‖x‖
  let D := max (R^g) ‖y‖
  have hother (i : WedgeCoords g) (hi : i≠k) : ‖P i‖≤D := by
    rcases i with i|i
    · have hil : i.val≤g := by
        have his := i.isLt
        have hi' : i.val≠g+1 := fun hh => hi (congrArg Sum.inl (Fin.ext hh))
        omega
      change ‖x^i.val‖≤D
      rw [norm_pow]
      exact ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right (1:ℝ) ‖x‖) _).trans
        (pow_le_pow_right₀ (le_max_left (1:ℝ) ‖x‖) hil)).trans (le_max_left _ _)
    · exact le_max_right _ _
  have hraw : IsNormedWedgeMax P Q D := by
    refine ⟨?_,?_⟩
    · intro i j
      by_cases hi : i=k <;> by_cases hj : j=k
      · subst i; subst j; simp; exact (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _).trans (le_max_left _ _)
      · subst i
        simpa [Q,infinityHomogeneousTuple,k,hj] using hother j hj
      · subst j
        simpa [Q,infinityHomogeneousTuple,k,hi] using hother i hi
      · simp [Q,infinityHomogeneousTuple,k,hi,hj]
        exact (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _).trans (le_max_left _ _)
    · by_cases h : R^g≤‖y‖
      · let j : WedgeCoords g := Sum.inr 0
        exact ⟨j,k,by simp [j,k,P,Q,powOrdinate,infinityHomogeneousTuple,D,max_eq_right h]⟩
      · by_cases hx : ‖x‖≤1
        · let i : WedgeCoords g := Sum.inl ⟨0,by omega⟩
          refine ⟨i,k,?_⟩
          have hne : i≠k := by intro hh; have hn := Fin.ext_iff.mp (Sum.inl.inj hh); simpa [i,k] using hn
          have hR : R=1 := max_eq_left hx
          simp [P,Q,infinityHomogeneousTuple,powOrdinate,i,k,hne,D,max_eq_left (le_of_not_ge h),hR]
        · let i : WedgeCoords g := Sum.inl ⟨g,by omega⟩
          refine ⟨i,k,?_⟩
          have hne : i≠k := by intro hh; have hn := Fin.ext_iff.mp (Sum.inl.inj hh); simpa [i,k] using hn
          have hR : R=‖x‖ := max_eq_right (le_of_not_ge hx)
          simp [P,Q,infinityHomogeneousTuple,powOrdinate,i,k,hne,D,max_eq_left (le_of_not_ge h),hR,norm_pow]
  have h := normed_wedge_max_scale P Q D (projectiveChartScale g x) 1 hraw
  change IsNormedWedgeMax (fun i => projectiveChartScale g x * powOrdinate g x y i)
    (fun i => infinityHomogeneousTuple g i) (graphDistanceToInfinity g x y)
  simpa only [norm_one,mul_one,one_mul,projectiveChartScale_norm,graphDistanceToInfinity,
    normalizedLocalCurveTuple,div_eq_inv_mul,R,D,P,Q] using h
end DotFaltActualTensorJet
end

-- FaltInfinitySquaredDistanceHeight
section
namespace DotFaltActualTensorJet
open DotFaltIncidence
variable {K : Type*} [NormedField K]
theorem distance_to_infinity_squared_identity (g : ℕ) (x y : K) :
    let M := max 1 ‖x‖
    (graphDistanceToInfinity g x y)^2*M=max M⁻¹ (‖y‖^2/M^(2*g+1)) := by
  intro M
  have hM : 0<M := zero_lt_one.trans_le (le_max_left _ _)
  have hm : (max (M^g) ‖y‖)^2=max ((M^g)^2) (‖y‖^2) := by
    rcases le_total (M^g) ‖y‖ with h|h
    · rw [max_eq_right h,max_eq_right (pow_le_pow_left₀ (pow_nonneg hM.le _) h 2)]
    · rw [max_eq_left h,max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  have hF : graphDistanceToInfinity g x y = max (M^g) ‖y‖/M^(g+1) := rfl
  rw [hF,div_pow,hm, mul_comm (_ / _),←mul_div_assoc,mul_max_of_nonneg _ _ hM.le]
  rw [←max_div_div_right (by positivity : 0≤(M^(g+1))^2)]
  congr 1
  · have hp : (M^(g+1))^2 = M^2*(M^g)^2 := by rw [pow_succ' M g,mul_pow]
    rw [hp]
    field_simp [hM.ne'] <;> ring
  · rw [←pow_mul,show (g+1)*2=2*g+1+1 by omega,pow_succ M (2*g+1)]
    field_simp [hM.ne'] <;> simp only [pow_succ] <;> ring
theorem nonarch_distance_to_infinity_squared
    (hna : ∀ x y : K, ‖x+y‖≤max ‖x‖ ‖y‖)
    (g : ℕ) (c x y : K) (hc : ‖c‖≤1) (hxy : y^2=x^(2*g+1)+c) :
    (graphDistanceToInfinity g x y)^2*max 1 ‖x‖=1 := by
  rw [distance_to_infinity_squared_identity]
  by_cases hx : ‖x‖≤1
  · have hy := affine_ordinate_is_in_unit_disk hna g c x y hc hx hxy
    rw [max_eq_left hx,inv_one,one_pow,div_one,max_eq_left (pow_le_one₀ (norm_nonneg _) hy)]
  · have hxl : 1<‖x‖ := lt_of_not_ge hx
    have hpow : 1<‖x‖^(2*g+1) := one_lt_pow₀ hxl (by omega)
    have hyy : ‖y‖^2=‖x‖^(2*g+1) := by
      rw [←norm_pow,hxy,add_comm]
      simpa only [norm_pow] using norm_add_eq_right_of_nonarch_lt hna c (x^(2*g+1))
        (by rw [norm_pow]; exact hc.trans_lt hpow)
    rw [max_eq_right hxl.le,hyy,div_self (ne_of_gt (zero_lt_one.trans hpow)),
      max_eq_right (inv_le_one_of_one_le₀ hxl.le)]
end DotFaltActualTensorJet
end

-- FaltArchInfinityHeightComparison
section
namespace DotFaltActualTensorJet
open DotFaltReciprocity
variable {K : Type*} [NormedField K]
theorem arch_distance_to_infinity_log_height_comparison
    (g : ℕ) (c : K) :
    ∃ E : ℝ, 0≤E ∧ ∀ x y : K, y^2=x^(2*g+1)+c →
      |-Real.log (graphDistanceToInfinity g x y)-
        Real.log (max 1 ‖x‖)/2|≤E := by
  let R := 2*(1+‖c‖)
  have hR : 1≤R := by dsimp [R]; have := norm_nonneg c; linarith
  let l := min R⁻¹ (1/2:ℝ)
  have hl : 0<l := lt_min (inv_pos.mpr (zero_lt_one.trans_le hR)) (by norm_num)
  let u := 1+‖c‖
  let E := max |Real.log l| |Real.log u|/2
  refine ⟨E,div_nonneg ((abs_nonneg _).trans (le_max_left _ _)) (by norm_num),?_⟩
  intro x y hxy
  let M := max 1 ‖x‖
  let δ := graphDistanceToInfinity g x y
  have hM₁ : 1≤M := le_max_left _ _
  have hM : 0<M := zero_lt_one.trans_le hM₁
  have hMp : 0<M^(2*g+1) := pow_pos hM _
  have hNorm := distance_to_infinity_squared_identity g x y
  change δ^2*M=max M⁻¹ (‖y‖^2/M^(2*g+1)) at hNorm
  have hLow : l≤δ^2*M := by
    rw [hNorm]
    by_cases hSm : M≤R
    · exact (min_le_left _ _).trans (((inv_le_inv₀ (zero_lt_one.trans_le hR) hM).2 hSm).trans
        (le_max_left _ _))
    · have hL : R<M := lt_of_not_ge hSm
      have hX : M=‖x‖ := by
        have hx : ¬‖x‖≤1 := by
          intro h
          have hMr : M=1 := max_eq_left h
          linarith only [hMr,hL,hR]
        exact max_eq_right (le_of_lt (lt_of_not_ge hx))
      have hpow : M≤M^(2*g+1) := by
        simpa only [pow_one] using
          pow_le_pow_right₀ hM₁ (by omega : 1≤2*g+1)
      have hrev := norm_sub_le (y^2) c
      rw [show y^2-c=x^(2*g+1) by rw [hxy,add_sub_cancel_right],norm_pow,norm_pow,←hX] at hrev
      have hhalf : (1/2:ℝ)≤‖y‖^2/M^(2*g+1) := by
        apply (le_div_iff₀ hMp).mpr
        dsimp [R] at hL
        linarith only [hL,hpow,hrev]
      exact (min_le_right _ _).trans (hhalf.trans (le_max_right _ _))
  have hUp : δ^2*M≤u := by
    rw [hNorm]
    apply max_le
    · exact (inv_le_one_of_one_le₀ hM₁).trans (by dsimp [u]; linarith only [norm_nonneg c])
    · have h := norm_add_le (x^(2*g+1)) c
      rw [←hxy,norm_pow,norm_pow] at h
      have hp := pow_le_pow_left₀ (norm_nonneg x) (le_max_right (1:ℝ) ‖x‖) (2*g+1)
      have hm₁ : 1≤M^(2*g+1) := one_le_pow₀ hM₁
      apply (div_le_iff₀ hMp).mpr
      dsimp [u]
      nlinarith only [h,hp,mul_le_mul_of_nonneg_left hm₁ (norm_nonneg c)]
  have hδ : 0<δ := by
    have h₀ : 0≤δ := by
      dsimp [δ,graphDistanceToInfinity]
      positivity
    by_contra! h
    rw [le_antisymm h h₀,zero_pow (by decide : (2:ℕ)≠0),zero_mul] at hLow
    exact hl.not_ge hLow
  have hlog := log_abs_le_of_pos_bounds l u (δ^2*M) hl hLow hUp
  rw [Real.log_mul (pow_pos hδ _).ne' hM.ne',Real.log_pow] at hlog
  change |-Real.log δ-Real.log M/2|≤E
  calc
    _ = |2*Real.log δ+Real.log M|/2 := by
      rw [show -Real.log δ-Real.log M/2=-(2*Real.log δ+Real.log M)/2 by ring,
        abs_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    _ ≤ E := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hlog) (by norm_num)
end DotFaltActualTensorJet
end

-- FaltLocalCoerciveGraphLog
section
namespace DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem local_graph_distance_self_reflection
    (g : ℕ) (x y : K) :
    localProjectiveGraphDistance g x (-y) x y=‖(2:K)*y‖/(max 1 ‖x‖)^(g+1) := by
  rw [local_graph_distance_of_wedge_max g x (-y) x y _
    (power_ordinate_self_reflected_wedge g x y)]
  have h : (max 1 ‖x‖)^(g+1)≠0 := by positivity
  field_simp [h]
theorem local_self_reflected_graph_log (g : ℕ) (x y : K) (hy : (2:K)*y≠0) :
    -Real.log (localProjectiveGraphDistance g x (-y) x y) =
      (g+1:ℕ)*Real.log (max 1 ‖x‖)-Real.log ‖(2:K)*y‖ := by
  rw [local_graph_distance_self_reflection,
    Real.log_div (norm_ne_zero_iff.mpr hy) (by positivity : (max 1 ‖x‖)^(g+1)≠0),
    Real.log_pow]
  ring
theorem nonarch_infinity_graph_log (hna : ∀ x y : K, ‖x+y‖≤max ‖x‖ ‖y‖)
    (g : ℕ) (c x y : K) (hc : ‖c‖≤1) (hxy : y^2=x^(2*g+1)+c) :
    -Real.log (graphDistanceToInfinity g x y)=Real.log (max 1 ‖x‖)/2 := by
  have hh := nonarch_distance_to_infinity_squared hna g c x y hc hxy
  have hδ : graphDistanceToInfinity g x y≠0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ)≠0),zero_mul] at hh
    exact zero_ne_one hh
  have h := congrArg Real.log hh
  rw [Real.log_mul (pow_ne_zero _ hδ) (by positivity),Real.log_pow,Real.log_one] at h
  push_cast at h
  linarith
end DotFaltActualTensorJet
end

-- FaltActualMatchedReflectionLocal
section
open Polynomial UniqueFactorizationMonoid
namespace DotFaltMumford
open DotFaltReciprocity DotFaltIncidence DotFaltActualTensorJet
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem log_norm_geometric_root_sum
    {K : Type*} [NormedField K] (e : ℚ →+* K) (r s : ℚ[X]) (hr : r.Monic)
    (hs : (r.map e).Splits) (hn : ∀ z∈(r.map e).roots,(s.map e).eval z≠0) :
    (((r.map e).roots).map (fun z => Real.log ‖(s.map e).eval z‖)).sum =
      Real.log ‖e (Algebra.norm ℚ (AdjoinRoot.mk r s))‖ := by
  rw [←local_orbit_product_of_rational_norm e r s hr hs]
  unfold rootEval
  rw [←log_multiset_product_of_pos _ _ (fun z hz => norm_pos_iff.mpr (hn z hz))]
  have h (T : Multiset K) (F : K → K) :
      (T.map (fun x => ‖F x‖)).prod=‖(T.map F).prod‖ := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons x T ih => simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul,ih]
  rw [h]
variable {g : ℕ} [Fact (Odd (2*g+1))] {c : ℚ} [Fact (c≠0)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualOrdinateDoubleNorm (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P) : ℚ :=
  let C₀ := actualOrbitChart g c P hP
  Algebra.norm ℚ (AdjoinRoot.mk C₀.r (C 2 * C₀.V))
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualLocalXOrbitHeight {K : Type} [NormedField K] [CharZero K]
    (P : Ideal (CurveAffineIntegers g c)) : ℝ :=
  ((actualClosedOrbitPoints (K:=K) g c P).map (fun z => Real.log (max 1 ‖z.1‖))).sum
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualLocalMatchedReflectionHeight {K : Type} [NormedField K] [CharZero K]
    (P : Ideal (CurveAffineIntegers g c)) : ℝ :=
  ((actualClosedOrbitPoints (K:=K) g c P).map (fun z =>
    -Real.log (localProjectiveGraphDistance g z.1 (-z.2) z.1 z.2))).sum
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_local_matched_reflection_height
    {K : Type} [NormedField K] [CharZero K] [IsAlgClosed K] (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P)
    (hn : ∀ z∈actualClosedOrbitPoints (K:=K) g c P,z.2≠0) :
    actualLocalMatchedReflectionHeight (K:=K) P =
      (g+1:ℕ)*actualLocalXOrbitHeight (K:=K) P-
      Real.log ‖(actualOrdinateDoubleNorm P hP:K)‖ := by
  let C₀ := actualOrbitChart g c P hP
  let e := Rat.castHom K
  let T := (C₀.r.map e).roots
  let x := fun z : K => (C₀.U.map e).eval z
  let y := fun z : K => (C₀.V.map e).eval z
  have hpy : ∀ z∈T,(2:K)*y z≠0 := by
    intro z hz
    have hm : (x z,y z)∈actualClosedOrbitPoints (K:=K) g c P := by
      rw [actualClosedOrbitPoints_prime g c P hP]
      exact Multiset.mem_map.mpr ⟨z,hz,rfl⟩
    exact mul_ne_zero (by norm_num) (hn _ hm)
  have hEval (z : K) : ((C 2*C₀.V).map e).eval z=(2:K)*y z := by
    simp [y,e]
  have hlog := log_norm_geometric_root_sum e C₀.r (C 2*C₀.V) C₀.monic (IsAlgClosed.splits _)
    (fun z hz => hEval z ▸ hpy z hz)
  simp only [hEval] at hlog
  unfold actualLocalMatchedReflectionHeight actualLocalXOrbitHeight
  rw [actualClosedOrbitPoints_prime g c P hP]
  simp only [chartRootPoints,Multiset.map_map,Function.comp_apply]
  change (T.map (fun z => -Real.log (localProjectiveGraphDistance g (x z) (-y z) (x z) (y z)))).sum =
    (g+1:ℕ)*(T.map (fun z => Real.log (max 1 ‖x z‖))).sum-
    Real.log ‖e (Algebra.norm ℚ (AdjoinRoot.mk C₀.r (C 2*C₀.V)))‖
  rw [←hlog]
  have hh (M : Multiset K) (hM : ∀ z∈M,(2:K)*y z≠0) :
      (M.map (fun z => -Real.log (localProjectiveGraphDistance g (x z) (-y z) (x z) (y z)))).sum =
        (g+1:ℕ)*(M.map (fun z => Real.log (max 1 ‖x z‖))).sum-
        (M.map (fun z => Real.log ‖(2:K)*y z‖)).sum := by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,local_self_reflected_graph_log g _ _ (hM _ (by simp)),
        ih (fun z hz => hM z (Multiset.mem_cons_of_mem hz))]
      simp only [Multiset.map_cons,Multiset.sum_cons]
      ring
  exact hh T hpy
end DotFaltMumford
end

-- FaltActualMatchedReflectionGlobal
section
open UniqueFactorizationMonoid
open scoped Padic BigOperators
namespace DotFaltMumford
open DotFaltActualTensorJet DotFaltReciprocity DotFaltIncidence DotFaltGraphHomogenize
variable {g : ℕ} [Fact (Odd (2*g+1))] {c : ℚ} [Fact (c≠0)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualFiniteXOrbitHeight (p : ℕ) (P : Ideal (CurveAffineIntegers g c)) : ℝ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    actualLocalXOrbitHeight (K:=PadicAlgCl p) P
  else 0
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualFiniteMatchedReflectionHeight (p : ℕ) (P : Ideal (CurveAffineIntegers g c)) : ℝ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    actualLocalMatchedReflectionHeight (K:=PadicAlgCl p) P
  else 0
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_finite_matched_reflection_height (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P)
    (hn : ∀ p [Fact p.Prime], ∀ z∈actualClosedOrbitPoints (K:=PadicAlgCl p) g c P,z.2≠0)
    (hNorm : actualOrdinateDoubleNorm P hP≠0) (p : ℕ) :
    actualFiniteMatchedReflectionHeight p P =
      (g+1:ℕ)*actualFiniteXOrbitHeight p P-ratFiniteLog (actualOrdinateDoubleNorm P hP) p := by
  by_cases hp : p.Prime
  · letI : Fact p.Prime := ⟨hp⟩
    rw [actualFiniteMatchedReflectionHeight,dif_pos hp,actualFiniteXOrbitHeight,dif_pos hp,
      actual_local_matched_reflection_height P hP (hn p),
      padic_rat_cast_log_eq_finite_log p _ hNorm]
  · have hN (n : ℕ) : n.factorization p=0 := Nat.factorization_eq_zero_of_not_prime _ hp
    simp [actualFiniteMatchedReflectionHeight,actualFiniteXOrbitHeight,hp,ratFiniteLog,DotFaltChordal.facLog,hN]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_matched_reflection_height_on_places (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P)
    (hnA : ∀ z∈actualClosedOrbitPoints (K:=ℂ) g c P,z.2≠0)
    (hnF : ∀ p [Fact p.Prime], ∀ z∈actualClosedOrbitPoints (K:=PadicAlgCl p) g c P,z.2≠0)
    (hNorm : actualOrdinateDoubleNorm P hP≠0) (S : Finset ℕ)
    (hN : (actualOrdinateDoubleNorm P hP).num.natAbs.factorization.support⊆S)
    (hD : (actualOrdinateDoubleNorm P hP).den.factorization.support⊆S) :
    actualLocalMatchedReflectionHeight (K:=ℂ) P+
      ∑ p∈S,actualFiniteMatchedReflectionHeight p P =
      (g+1:ℕ)*(actualLocalXOrbitHeight (K:=ℂ) P+∑ p∈S,actualFiniteXOrbitHeight p P) := by
  have H := rational_orbit_norm_log_cancellation _ hNorm S hN hD
  rw [actual_local_matched_reflection_height P hP hnA,arch_rat_cast_log_eq_real_abs,
    show (∑ p∈S,actualFiniteMatchedReflectionHeight p P)=
      ∑ p∈S,((g+1:ℕ)*actualFiniteXOrbitHeight p P-ratFiniteLog (actualOrdinateDoubleNorm P hP) p)
      from Finset.sum_congr rfl (fun p _ => actual_finite_matched_reflection_height P hP hnF hNorm p),
    Finset.sum_sub_distrib,←Finset.mul_sum]
  linarith only [H]
end DotFaltMumford
end

-- FaltActualOrbitInfinityHalfHeight
section
open UniqueFactorizationMonoid
open scoped Padic BigOperators
namespace DotFaltMumford
open DotFaltActualTensorJet DotFaltIncidence
variable {g : ℕ} [Fact (Odd (2*g+1))] {c : ℚ} [Fact (c≠0)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem sum_multiset_sub_bound {X : Type*} (T : Multiset X) (F G : X → ℝ) (C : ℝ)
    (h : ∀ x∈T, |F x-G x|≤C) :
    |(T.map F).sum-(T.map G).sum|≤(T.card:ℝ)*C := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons x T ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    rw [show F x+(T.map F).sum-(G x+(T.map G).sum)=
      (F x-G x)+((T.map F).sum-(T.map G).sum) by ring]
    exact (abs_add_le _ _).trans (by
      have hh := add_le_add (h x (by simp)) (ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)))
      linarith only [hh])
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem multiset_sum_map_div_two {X : Type*} (T : Multiset X) (F : X → ℝ) :
    (T.map (fun x => F x/2)).sum=(T.map F).sum/2 := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons x T ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,ih]
    ring
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_arch_orbit_infinity_half_height :
    ∃ C : ℝ,0≤C ∧ ∀ (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P),
      |-localActualOrbitInfinityLog (K:=ℂ) P-actualLocalXOrbitHeight (K:=ℂ) P/2|≤
        (Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ P):ℝ)*C := by
  obtain ⟨C,hC,h⟩ := arch_distance_to_infinity_log_height_comparison g (c:ℂ)
  refine ⟨C,hC,?_⟩
  intro P hP
  let T := actualClosedOrbitPoints (K:=ℂ) g c P
  have hh := sum_multiset_sub_bound T
    (fun z => -Real.log (graphDistanceToInfinity g z.1 z.2))
    (fun z => Real.log (max 1 ‖z.1‖)/2) C
    (fun z hz => h z.1 z.2 (actual_orbit_curve_eq P hP z hz))
  rw [multiset_sum_map_neg_eq,multiset_sum_map_div_two,show T.card=Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ P)
    from actual_orbit_card_eq_finrank (K:=ℂ) P hP] at hh
  exact hh
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_finite_orbit_infinity_half_height (z : ℤ) [Fact ((z:ℚ)≠0)]
    (p : ℕ) (P : Ideal (CurveAffineIntegers g (z:ℚ))) (hP : Prime P) :
    -actualOrbitInfinityFiniteLog p P=actualFiniteXOrbitHeight p P/2 := by
  by_cases hp : p.Prime
  · letI : Fact p.Prime := ⟨hp⟩
    rw [actualOrbitInfinityFiniteLog,dif_pos hp,actualFiniteXOrbitHeight,dif_pos hp]
    unfold localActualOrbitInfinityLog actualLocalXOrbitHeight
    rw [←multiset_sum_map_neg_eq,←multiset_sum_map_div_two]
    congr 1
    apply Multiset.map_congr rfl
    intro x hx
    exact nonarch_infinity_graph_log (PadicAlgCl.isNonarchimedean p) g ((z:ℚ):PadicAlgCl p)
      x.1 x.2 (actual_integral_curve_finite_norm_le_one p z) (actual_orbit_curve_eq P hP x hx)
  · simp [actualOrbitInfinityFiniteLog,actualFiniteXOrbitHeight,hp]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualAdelicXOrbitHeight (P : Ideal (CurveAffineIntegers g c)) : ℝ :=
  actualLocalXOrbitHeight (K:=ℂ) P+∑ᶠ p : ℕ,actualFiniteXOrbitHeight p P
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_finite_x_orbit_support (z : ℤ) [Fact ((z:ℚ)≠0)]
    (P : Ideal (CurveAffineIntegers g (z:ℚ))) (hP : Prime P) :
    ∃ S : Finset ℕ, Function.support (fun p => actualFiniteXOrbitHeight p P) ⊆ ↑S := by
  obtain ⟨S,hS⟩ := actual_orbit_infinity_finite_support P hP
  refine ⟨S,fun p hp => ?_⟩
  apply hS
  intro hz
  apply hp
  have hh := actual_finite_orbit_infinity_half_height z p P hP
  change actualOrbitInfinityFiniteLog p P=0 at hz
  rw [hz,neg_zero] at hh
  change actualFiniteXOrbitHeight p P=0
  linarith only [hh]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_adelic_orbit_infinity_half_height (z : ℤ) [Fact ((z:ℚ)≠0)] :
    ∃ C : ℝ,0≤C ∧ ∀ (P : Ideal (CurveAffineIntegers g (z:ℚ))) (hP : Prime P),
      |-actualOrbitInfinityLog P-actualAdelicXOrbitHeight P/2|≤
        (Module.finrank ℚ (CurveAffineIntegers g (z:ℚ) ⧸ P):ℝ)*C := by
  obtain ⟨C,hC,hA⟩ := actual_arch_orbit_infinity_half_height (g:=g) (c:=(z:ℚ))
  refine ⟨C,hC,?_⟩
  intro P hP
  obtain ⟨S₁,h₁⟩ := actual_orbit_infinity_finite_support P hP
  obtain ⟨S₂,h₂⟩ := actual_finite_x_orbit_support z P hP
  let S := S₁∪S₂
  have ha : Function.support (fun p => actualOrbitInfinityFiniteLog p P)⊆↑S :=
    fun p hp => Finset.mem_union_left _ (h₁ hp)
  have hb : Function.support (fun p => actualFiniteXOrbitHeight p P)⊆↑S :=
    fun p hp => Finset.mem_union_right _ (h₂ hp)
  have h := Finset.sum_congr (rfl : S=S)
    (fun p _ => actual_finite_orbit_infinity_half_height z p P hP)
  rw [Finset.sum_neg_distrib,←Finset.sum_div] at h
  unfold actualOrbitInfinityLog actualAdelicXOrbitHeight
  rw [finsum_eq_sum_of_support_subset _ ha,finsum_eq_sum_of_support_subset _ hb]
  have he : -(localActualOrbitInfinityLog (K:=ℂ) P+∑ p∈S,actualOrbitInfinityFiniteLog p P)-
        (actualLocalXOrbitHeight (K:=ℂ) P+∑ p∈S,actualFiniteXOrbitHeight p P)/2 =
      -localActualOrbitInfinityLog (K:=ℂ) P-actualLocalXOrbitHeight (K:=ℂ) P/2 := by
    linarith only [h]
  rw [he]
  exact hA P hP
end DotFaltMumford
end

-- FaltActualEffectivePairSum
section
open UniqueFactorizationMonoid IsDedekindDomain
open scoped BigOperators
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 260000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem additive_eval_affine_ideal_as_multiset_sum (I : Ideal (CurveAffineIntegers g c)) (F : Ideal (CurveAffineIntegers g c) → ℝ) :
    (∑ p∈(affineDivisorOfIdeal g c I).support,
      ((affineDivisorOfIdeal g c I) p:ℝ)*F p.asIdeal)=(normalizedFactors I |>.map F).sum := by
  classical
  let f : ActualAffineDivisor g c →+ ℝ := Finsupp.liftAddHom (fun p : (HeightOneSpectrum (CurveAffineIntegers g c)) => intZsmulHom (F p.asIdeal))
  have hEval (q : Ideal (CurveAffineIntegers g c)) (hq : q∈normalizedFactors I) :
      f (affinePrimeDivisor g c q)=F q := by
    have hp : Prime q := prime_of_normalized_factor _ hq
    unfold affinePrimeDivisor
    rw [dif_pos hp]
    dsimp only [f]
    rw [Finsupp.liftAddHom_apply_single]
    simp only [intZsmulHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,one_zsmul]
  have he : f (affineDivisorOfIdeal g c I)=(normalizedFactors I |>.map F).sum := by
    unfold affineDivisorOfIdeal
    rw [map_multiset_sum,Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl hEval
  rw [←he]
  unfold f
  rw [Finsupp.liftAddHom_apply,Finsupp.sum]
  simp only [intZsmulHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,zsmul_eq_mul]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_raw_pair_effective_sum (I J : Ideal (CurveAffineIntegers g c)) :
    rawAdelicAffineDivisorPair g c (affineDivisorOfIdeal g c I) (affineDivisorOfIdeal g c J)=
      ((normalizedFactors J).map (fun p => ((normalizedFactors I).map (actualAdelicAffinePrimePair p)).sum)).sum := by
  rw [raw_pair_affine_ideal_source_as_sum]
  exact additive_eval_affine_ideal_as_multiset_sum g c J (fun p : Ideal (CurveAffineIntegers g c) => ((normalizedFactors I).map (actualAdelicAffinePrimePair p)).sum)
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_divisor_infinity_log_effective (z : ℤ) [Fact ((z:ℚ)≠0)]
    (I : Ideal (CurveAffineIntegers g (z:ℚ))) :
    actualDivisorInfinityLog g z (affineDivisorOfIdeal g (z:ℚ) I)=
      ((normalizedFactors I).map (actualOrbitInfinityLog (g:=g) (c:=(z:ℚ)))).sum := by
  unfold actualDivisorInfinityLog Finsupp.sum
  exact additive_eval_affine_ideal_as_multiset_sum g (z:ℚ) I _
end DotFaltMumford
end

-- FaltActualOrbitPairGlobalLower
section
open UniqueFactorizationMonoid
open scoped Padic
namespace DotFaltMumford
open DotFaltActualTensorJet
variable {g : ℕ} [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_affine_pair_finite_nonneg (p : ℕ) (P Q : Ideal (CurveAffineIntegers g (c:ℚ)))
    (hP : Prime P) (hQ : Prime Q) :
    0≤actualAffinePrimePairFinite p P Q := by
  by_cases hp : p.Prime
  · letI : Fact p.Prime := ⟨hp⟩
    rw [actualAffinePrimePairFinite,dif_pos hp]
    unfold localActualAffinePrimePair
    apply Multiset.sum_nonneg
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp ha
    apply Multiset.sum_nonneg
    intro b hb
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hb
    let δ := localProjectiveGraphDistance g x.1 x.2 y.1 y.2
    have h₂ : δ≤1 := by
      have hna := PadicAlgCl.isNonarchimedean p
      have htri (z w : PadicAlgCl p) : ‖z-w‖≤1*max ‖z‖ ‖w‖ := by
        simpa only [sub_eq_add_neg,norm_neg,one_mul] using hna z (-w)
      have hc := DotFaltIncidence.actual_integral_curve_finite_norm_le_one p c
      have hh := local_graph_distance_uniform_bound 1 (by norm_num) htri g x.1 x.2 y.1 y.2 1 le_rfl
        (by simpa only [one_mul] using (nonarch_ordinate_uniform_bound hna g
          ((c:ℚ):PadicAlgCl p) x.1 x.2 hc (actual_orbit_curve_eq P hP x hx)))
        (by simpa only [one_mul] using (nonarch_ordinate_uniform_bound hna g
          ((c:ℚ):PadicAlgCl p) y.1 y.2 hc (actual_orbit_curve_eq Q hQ y hy)))
      simpa [δ] using hh
    have h₁ : 0≤δ := by
      unfold δ localProjectiveGraphDistance
      refine div_nonneg ?_ (by positivity)
      let F : WedgeCoords g × WedgeCoords g → ℝ := fun ij =>
        ‖powOrdinate g x.1 x.2 ij.1*powOrdinate g y.1 y.2 ij.2-
          powOrdinate g x.1 x.2 ij.2*powOrdinate g y.1 y.2 ij.1‖
      let j : WedgeCoords g × WedgeCoords g := (Sum.inr (),Sum.inr ())
      exact (show 0≤F j from norm_nonneg _).trans (Finset.le_sup' F (Finset.mem_univ j))
    exact neg_nonneg.mpr (Real.log_nonpos h₁ h₂)
  · simp [actualAffinePrimePairFinite,hp]
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_adelic_pair_uniform_lower (P Q : Ideal (CurveAffineIntegers g (c:ℚ))) (hP : Prime P) (hQ : Prime Q) :
    -Real.log (2*(1+‖((c:ℚ):ℂ)‖)^2)*(Module.finrank ℚ ((CurveAffineIntegers g (c:ℚ)) ⧸ P):ℝ)*
       (Module.finrank ℚ ((CurveAffineIntegers g (c:ℚ)) ⧸ Q):ℝ)≤actualAdelicAffinePrimePair P Q := by
  unfold actualAdelicAffinePrimePair
  exact (local_actual_pair_arch_lower P Q hP hQ).trans
    (le_add_of_nonneg_right (finsum_nonneg (fun p => actual_affine_pair_finite_nonneg c p P Q hP hQ)))
end DotFaltMumford
end

-- FaltActualNonbranchReflectionNorm
section
open Polynomial UniqueFactorizationMonoid
open scoped Padic
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltReciprocity DotFaltGraphHomogenize DotFaltInvolution DotFaltOverlap
variable {g : ℕ} [Fact (Odd (2*g+1))] {c : ℚ} [Fact (c≠0)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_orbit_ordinate_ne_zero_of_not_mem
    {K : Type} [NormedField K] [CharZero K] [IsAlgClosed K] (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P)
    (hn : yA (2*g+1) c∉P) (z : K×K) (hz : z∈actualClosedOrbitPoints (K:=K) g c P) :
    z.2≠0 := by
  let C₀ := actualOrbitChart g c P hP
  rw [actualClosedOrbitPoints_prime g c P hP] at hz
  obtain ⟨_,hc,hContract⟩ := C₀.orbit K
  have hEq := hc z hz
  have hP' := (hContract z hEq).mp hz
  let f := ((X:K[X])^(2*g+1)+C (c:K))
  let E := rational_geometric_eval g c (Fact.out : c≠0) z.1 z.2 hEq
  have he := (rational_geometric_eval_coordinates g c (Fact.out : c≠0) z.1 z.2 hEq).2
  change E (yA (2*g+1) c)=z.2 at he
  have hker : (contentPointIdeal f z.1 z.2).comap (affineSplitBaseMap (K:=K) g c (Fact.out : c≠0)) =
      RingHom.ker E.toRingHom := by
    rw [←geometric_point_ideal_kernel f z.1 z.2 hEq]
    rfl
  intro h
  apply hn
  rw [←hP',hker]
  exact he.trans h
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_ordinate_double_norm_ne_zero (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P)
    (hn : yA (2*g+1) c∉P) :
    actualOrdinateDoubleNorm P hP≠0 := by
  let C₀ := actualOrbitChart g c P hP
  let e := Rat.castHom ℂ
  suffices he : e (actualOrdinateDoubleNorm P hP)≠0 from fun hz => he (by rw [hz,map_zero])
  change e (Algebra.norm ℚ (AdjoinRoot.mk C₀.r (C 2*C₀.V)))≠0
  rw [←local_orbit_product_of_rational_norm e C₀.r _ C₀.monic (IsAlgClosed.splits _)]
  unfold rootEval
  apply Multiset.prod_ne_zero
  intro hz
  obtain ⟨s,hs,he⟩ := Multiset.mem_map.mp hz
  have hx : ((C₀.U.map e).eval s,(C₀.V.map e).eval s)∈actualClosedOrbitPoints (K:=ℂ) g c P := by
    rw [actualClosedOrbitPoints_prime g c P hP]
    exact Multiset.mem_map.mpr ⟨s,hs,rfl⟩
  have hnz := actual_orbit_ordinate_ne_zero_of_not_mem P hP hn _ hx
  have he' : (2:ℂ)*(C₀.V.map e).eval s=0 := by simpa [e] using he
  exact (mul_ne_zero (by norm_num) hnz) he'
end DotFaltMumford
end

-- FaltActualMatchedReflectionAdelic
section
open UniqueFactorizationMonoid
open scoped Padic BigOperators
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltReciprocity
variable {g : ℕ} [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1650000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualAdelicMatchedReflectionHeight (P : Ideal (CurveAffineIntegers g (c:ℚ))) : ℝ :=
  actualLocalMatchedReflectionHeight (K:=ℂ) P+∑ᶠ p : ℕ,actualFiniteMatchedReflectionHeight p P
set_option maxHeartbeats 1650000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_adelic_matched_reflection_height (P : Ideal (CurveAffineIntegers g (c:ℚ))) (hP : Prime P)
    (hY : yA (2*g+1) (c:ℚ)∉P) :
    actualAdelicMatchedReflectionHeight c P=(g+1:ℕ)*actualAdelicXOrbitHeight P := by
  classical
  let N := actualOrdinateDoubleNorm P hP
  have hN : N≠0 := actual_ordinate_double_norm_ne_zero P hP hY
  have hnA (z : ℂ × ℂ) (hz : z∈actualClosedOrbitPoints (K:=ℂ) g (c:ℚ) P) : z.2≠0 :=
    actual_orbit_ordinate_ne_zero_of_not_mem P hP hY z hz
  have hnF (p : ℕ) [Fact p.Prime] (z : PadicAlgCl p × PadicAlgCl p)
      (hz : z∈actualClosedOrbitPoints (K:=PadicAlgCl p) g (c:ℚ) P) : z.2≠0 :=
    actual_orbit_ordinate_ne_zero_of_not_mem P hP hY z hz
  obtain ⟨T,hT⟩ := actual_finite_x_orbit_support c P hP
  let S := T∪N.num.natAbs.factorization.support∪N.den.factorization.support
  have hSup : Function.support (fun p => actualFiniteXOrbitHeight p P)⊆↑S :=
    fun p hp => Finset.mem_union_left _ (Finset.mem_union_left _ (hT hp))
  have hns : N.num.natAbs.factorization.support⊆S :=
    fun p hp => Finset.mem_union_left _ (Finset.mem_union_right _ hp)
  have hds : N.den.factorization.support⊆S :=
    fun p hp => Finset.mem_union_right _ hp
  have hFS : Function.support (fun p => actualFiniteMatchedReflectionHeight p P)⊆↑S := by
    intro p hp
    by_contra hn
    apply hp
    have hn' (h : p∈S) : False := hn h
    have hX : actualFiniteXOrbitHeight p P=0 := not_not.mp (fun h => hn' (hSup h))
    have hNum : N.num.natAbs.factorization p=0 := Finsupp.notMem_support_iff.mp
      (fun h => hn' (hns h))
    have hDen : N.den.factorization p=0 := Finsupp.notMem_support_iff.mp
      (fun h => hn' (hds h))
    change actualFiniteMatchedReflectionHeight p P=0
    rw [actual_finite_matched_reflection_height P hP hnF hN p,hX,mul_zero,zero_sub]
    simp only [ratFiniteLog,DotFaltChordal.facLog,show actualOrdinateDoubleNorm P hP=N from rfl,
      hNum,hDen,Nat.cast_zero,zero_mul,sub_zero,neg_zero]
  unfold actualAdelicMatchedReflectionHeight actualAdelicXOrbitHeight
  rw [finsum_eq_sum_of_support_subset _ hFS,finsum_eq_sum_of_support_subset _ hSup]
  exact actual_matched_reflection_height_on_places P hP hnA hnF hN S hns hds
end DotFaltMumford
end
