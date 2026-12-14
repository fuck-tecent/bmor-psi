import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk045

-- FaltActualRawPairCenteringAbsolute
section
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1300000 in
theorem actual_raw_pair_centering_absolute (A B U V : (ActualAffineDivisor g (c:ℚ))) (r t : ℕ) (C₁ C₂ C₃ : ℝ)
    (hu : |rawAdelicAffineDivisorPair g (c:ℚ) U B+actualDivisorInfinityLog g c B|≤C₁)
    (hv : |rawAdelicAffineDivisorPair g (c:ℚ) V A+actualDivisorInfinityLog g c A|≤C₂)
    (huv : |rawAdelicAffineDivisorPair g (c:ℚ) U V|≤C₃) :
    |rawAdelicAffineDivisorPair g (c:ℚ) (A-r • U) (B-t • V)-
      (rawAdelicAffineDivisorPair g (c:ℚ) A B+
        (r:ℝ)*actualDivisorInfinityLog g c B+(t:ℝ)*actualDivisorInfinityLog g c A)|≤
      (r:ℝ)*C₁+(t:ℝ)*C₂+(r:ℝ)*(t:ℝ)*C₃ := by
  let P := rawAdelicAffineDivisorPair g (c:ℚ)
  let I := actualDivisorInfinityLog g c
  change |P (A-r • U) (B-t • V)-(P A B+(r:ℝ)*I B+(t:ℝ)*I A)|≤_
  have he : P (A-r • U) (B-t • V) =
      P A B-(t:ℝ)*P A V-(r:ℝ)*P U B+(r:ℝ)*(t:ℝ)*P U V := by
    simp only [map_sub,map_nsmul,AddMonoidHom.sub_apply,AddMonoidHom.nsmul_apply,nsmul_eq_mul]
    ring
  rw [he,show P A V=P V A from raw_adelic_affine_divisor_pair_comm g (c:ℚ) A V]
  have hEq : P A B-(t:ℝ)*P V A-(r:ℝ)*P U B+(r:ℝ)*(t:ℝ)*P U V-
      (P A B+(r:ℝ)*I B+(t:ℝ)*I A) =
      (-(r:ℝ)*(P U B+I B)-(t:ℝ)*(P V A+I A))+(r:ℝ)*(t:ℝ)*P U V := by ring
  rw [hEq]
  have h₁ : |-(r:ℝ)*(P U B+I B)-(t:ℝ)*(P V A+I A)|≤
      |-(r:ℝ)*(P U B+I B)|+|(t:ℝ)*(P V A+I A)| := by
    simpa only [sub_eq_add_neg,abs_neg] using
      (abs_add_le (-(r:ℝ)*(P U B+I B)) (-((t:ℝ)*(P V A+I A))))
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤(r:ℝ)),
    abs_of_nonneg (by positivity : 0≤(t:ℝ))] at h₁
  have h₂ : |(r:ℝ)*(t:ℝ)*P U V|≤(r:ℝ)*(t:ℝ)*C₃ := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(r:ℝ)*(t:ℝ))]
    exact mul_le_mul_of_nonneg_left huv (by positivity)
  exact (abs_add_le _ _).trans (add_le_add
    (h₁.trans (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
      (mul_le_mul_of_nonneg_left hv (by positivity)))) h₂)
end DotFaltMumford
end

-- FaltModeledDegreeOneAbsolute
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1850000 in
set_option synthInstance.maxHeartbeats 260000 in
local instance : IsDedekindDomain (CurveAffineIntegers g (c:ℚ)) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) (c:ℚ)
set_option maxHeartbeats 1850000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem modeled_class_pairing_degree_one_absolute (hg : 0<g) (b : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ ℝ)
    (hModel : ModelsActualRawPairing g c b) :
    ∃ C : ℝ,0≤C ∧ ∀ I J : Ideal (CurveAffineIntegers g (c:ℚ)), I≠⊥ → J≠⊥ →
      actualAffineIdealDegree g (c:ℚ) I=1 → actualAffineIdealDegree g (c:ℚ) J=1 →
      let A := affineDivisorOfIdeal g (c:ℚ) I
      let B := affineDivisorOfIdeal g (c:ℚ) J
      Disjoint A.support B.support →
      |rawAdelicAffineDivisorPair g (c:ℚ) A B+actualDivisorInfinityLog g c A+
        actualDivisorInfinityLog g c B-b (affineDivisorClass g (c:ℚ) A) (affineDivisorClass g (c:ℚ) B)|≤C := by
  classical
  obtain ⟨K,hK,hCompare⟩ := hModel
  obtain ⟨M,N,hM,hN,hMove⟩ := fixed_actual_centering_corrections g c hg
  refine ⟨2*M+N+K,by positivity,?_⟩
  intro I J hI hJ hIr hJr A B hAB
  have hcard : A.support.card+B.support.card≤2*g := by
    have h₁ := effective_actual_support_card_le_degree g (c:ℚ) I
    have h₂ := effective_actual_support_card_le_degree g (c:ℚ) J
    change A.support.card≤actualAffineIdealDegree g (c:ℚ) I at h₁
    change B.support.card≤actualAffineIdealDegree g (c:ℚ) J at h₂
    omega
  obtain ⟨u,v,hUV,hUA,hUB,hVA,hVB,hP,hQ⟩ := hMove A B hcard
  let U := actualInfinityReplacement g (c:ℚ) u.a u.b
  let V₀ := actualInfinityReplacement g (c:ℚ) v.a v.b
  let A₀ := centeredEffectiveAffineDivisor g (c:ℚ) I u.a u.b
  let B₀ := centeredEffectiveAffineDivisor g (c:ℚ) J v.a v.b
  have hA₀ : A₀.val=A-1 • U := by
    change A-actualAffineIdealDegree g (c:ℚ) I • U=_
    rw [hIr]
  have hB₀ : B₀.val=B-1 • V₀ := by
    change B-actualAffineIdealDegree g (c:ℚ) J • V₀=_
    rw [hJr]
  have hD : Disjoint A₀.val.support B₀.val.support := by
    rw [hA₀,hB₀]
    apply Finset.disjoint_left.mpr
    intro p hp hq
    rcases Finset.mem_union.mp (centered_support_subset_union g c A U 1 hp) with ha|ha <;>
      rcases Finset.mem_union.mp (centered_support_subset_union g c B V₀ 1 hq) with hb|hb
    · exact Finset.disjoint_left.mp hAB ha hb
    · exact Finset.disjoint_left.mp hVA hb ha
    · exact Finset.disjoint_left.mp hUB ha hb
    · exact Finset.disjoint_left.mp hUV ha hb
  have hmBound : 2*1*(2*g+1)≤2*(4*(2*g+1)^2) := by
    have hr' : 1≤2*g+1 := by omega
    calc
      _ ≤ 2*(2*g+1)*(2*g+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hr')
      _ = 2*(2*g+1)^2 := by ring
      _ ≤ 2*(4*(2*g+1)^2) := by omega
  have hbound (W : (ActualAffineDivisor g (c:ℚ))) (hW : AffineDivisorPresentedBound g (c:ℚ) W (2*1*(2*g+1))) :
      AffineDivisorPresentedBound g (c:ℚ) W (2*(4*(2*g+1)^2)) := by
    obtain ⟨I,J,hI,hJ,hM,hEq⟩ := hW
    exact ⟨I,J,hI,hJ,hM.trans hmBound,hEq⟩
  have hAb := centered_effective_affine_divisor_presented_bound g (c:ℚ) I hI u.a u.b
  have hBb := centered_effective_affine_divisor_presented_bound g (c:ℚ) J hJ v.a v.b
  rw [hIr] at hAb
  rw [hJr] at hBb
  have hBnd := hCompare A₀ B₀ (hbound _ hAb) (hbound _ hBb) hD
  have ha : actualDegZeroClass g c A₀=affineDivisorClass g (c:ℚ) A :=
    centered_effective_affine_divisor_class g (c:ℚ) I u.a u.b
  have hb : actualDegZeroClass g c B₀=affineDivisorClass g (c:ℚ) B :=
    centered_effective_affine_divisor_class g (c:ℚ) J v.a v.b
  rw [ha,hb,hA₀,hB₀] at hBnd
  have hI₀ := effective_affine_divisor_presented_bound g (c:ℚ) I hI
  have hJ₀ := effective_affine_divisor_presented_bound g (c:ℚ) J hJ
  rw [hIr] at hI₀
  rw [hJr] at hJ₀
  obtain ⟨h₁,h₂⟩ := hQ 1 hI₀ hJ₀
  have hh := actual_raw_pair_centering_absolute g c A B U V₀ 1 1
    ((1:ℕ)*M) ((1:ℕ)*M) N h₁ h₂ hP
  simp only [Nat.cast_one,one_mul] at hh
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [(abs_le.mp hh).2,(abs_le.mp hBnd).1]
  · linarith only [(abs_le.mp hh).1,(abs_le.mp hBnd).2]
end DotFaltMumford
end

-- FaltActualRationalXHeight
section
open UniqueFactorizationMonoid IsDedekindDomain
open scoped Padic nonZeroDivisors BigOperators
namespace DotFaltMumford
open DotFaltChordal DotFaltActualTensorJet
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 260000 in
local instance : IsDedekindDomain (CurveAffineIntegers g (c:ℚ)) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) (c:ℚ)
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem class_of_rational_point_ideal (p : (ActualRationalCurvePoints g c)) :
    affineDivisorClass g (c:ℚ) (affineDivisorOfIdeal g (c:ℚ) ((actualRationalPointIdeal g c) p))=actualPointAddClass g c p := by
  rw [class_of_affine_divisor_of_ideal g (c:ℚ) _ (actual_rational_point_ideal_prime g c p).ne_zero]
  rfl
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_rational_finite_x_height (p : (ActualRationalCurvePoints g c)) (hp : p.val.2≠0) (n : ℕ) :
    actualFiniteXOrbitHeight n ((actualRationalPointIdeal g c) p)=facLog p.val.1.den n := by
  by_cases hn : n.Prime
  · letI : Fact n.Prime := ⟨hn⟩
    rw [actualFiniteXOrbitHeight,dif_pos hn]
    unfold actualLocalXOrbitHeight
    rw [actual_rational_nonbranch_orbit g c p hp,Multiset.map_singleton,Multiset.sum_singleton]
    have h := PadicAlgCl.norm_extends n (p.val.1:ℚ_[n])
    simp only [map_ratCast] at h
    change Real.log (max 1 ‖(p.val.1:PadicAlgCl n)‖)=_
    rw [h,padic_rat_log_max_one]
    rfl
  · have hz : p.val.1.den.factorization n=0 := Nat.factorization_eq_zero_of_not_prime _ hn
    simp [actualFiniteXOrbitHeight,facLog,hn,hz]
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_rational_adelic_x_height (p : (ActualRationalCurvePoints g c)) (hp : p.val.2≠0) :
    actualAdelicXOrbitHeight ((actualRationalPointIdeal g c) p)=Height.logHeight₁ p.val.1 := by
  unfold actualAdelicXOrbitHeight actualLocalXOrbitHeight
  rw [actual_rational_nonbranch_orbit g c p hp,Multiset.map_singleton,Multiset.sum_singleton]
  have he : ‖(p.val.1:ℂ)‖=|(p.val.1:ℝ)| := by
    rw [←Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
  rw [he,weighted_point_x_height g p.property]
  simp only [actual_rational_finite_x_height g c p hp]
  unfold finitePart
  have hS : Function.support (fun n => facLog p.val.1.den n)⊆↑p.val.1.den.factorization.support := by
    intro n hn
    by_contra hh
    apply hn
    simp [facLog,Finsupp.notMem_support_iff.mp hh]
  rw [finsum_eq_sum_of_support_subset _ hS]
  rfl
end DotFaltMumford
end

-- FaltActualRationalCenteredGraphClose
section
open IsDedekindDomain UniqueFactorizationMonoid
open scoped BigOperators
namespace DotFaltMumford
open DotFaltActualTensorJet DotFaltChordal
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1850000 in
set_option synthInstance.maxHeartbeats 260000 in
local instance : IsDedekindDomain (CurveAffineIntegers g (c:ℚ)) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) (c:ℚ)
set_option maxHeartbeats 1850000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_rational_point_ideal_injective (hg : 0<g) : Function.Injective (actualRationalPointIdeal g c) := by
  intro p q h
  apply actual_point_add_class_injective g c hg
  rw [←class_of_rational_point_ideal g c p,←class_of_rational_point_ideal g c q,h]
set_option maxHeartbeats 1850000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_rational_point_support_disjoint (p q : (ActualRationalCurvePoints g c)) (h : (actualRationalPointIdeal g c) p≠(actualRationalPointIdeal g c) q) :
    Disjoint ((affineDivisorOfIdeal g (c:ℚ)) ((actualRationalPointIdeal g c) p)).support ((affineDivisorOfIdeal g (c:ℚ)) ((actualRationalPointIdeal g c) q)).support := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hp hq
  have hP0 := Finsupp.mem_support_iff.mp hp
  have hQ0 := Finsupp.mem_support_iff.mp hq
  rw [affine_divisor_of_ideal_coeff,actual_rational_point_factors] at hP0 hQ0
  have hp' : v.asIdeal=(actualRationalPointIdeal g c) p := by by_contra he; simp [he] at hP0
  have hq' : v.asIdeal=(actualRationalPointIdeal g c) q := by by_contra he; simp [he] at hQ0
  exact h (hp'.symm.trans hq')
set_option maxHeartbeats 1850000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_rational_centered_reflected_graph_close (hg : 0<g) (b : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ ℝ)
    (hModel : ModelsActualRawPairing g c (-b)) :
    ∃ C : ℝ,0≤C ∧ ∀ (p q : (ActualRationalCurvePoints g c)),p.val.2≠0 → q.val.2≠0 →
      actualRationalReflectPoint g c p≠q →
      |actualAdelicAffinePrimePair ((actualRationalPointIdeal g c) (actualRationalReflectPoint g c p)) ((actualRationalPointIdeal g c) q)-
         (Height.logHeight₁ p.val.1+Height.logHeight₁ q.val.1)/2-b ((actualPointAddClass g c) p) ((actualPointAddClass g c) q)|≤C := by
  obtain ⟨K,hK,hCompare⟩ := modeled_class_pairing_degree_one_absolute g c hg (-b) hModel
  obtain ⟨E,hE,hInf⟩ := actual_adelic_orbit_infinity_half_height (g:=g) c
  refine ⟨K+2*E,by positivity,?_⟩
  intro p q hp hq hne
  let p' := actualRationalReflectPoint g c p
  have hp' : p'.val.2≠0 := neg_ne_zero.mpr hp
  have hP := actual_rational_point_ideal_prime g c p'
  have hQ := actual_rational_point_ideal_prime g c q
  have hsep : (actualRationalPointIdeal g c) p'≠(actualRationalPointIdeal g c) q := (actual_rational_point_ideal_injective g c hg).ne hne
  have hh := hCompare ((actualRationalPointIdeal g c) p') ((actualRationalPointIdeal g c) q) hP.ne_zero hQ.ne_zero
    (actual_rational_nonbranch_degree g c p' hp') (actual_rational_nonbranch_degree g c q hq)
    (actual_rational_point_support_disjoint g c p' q hsep)
  rw [actual_raw_pair_effective_sum,actual_divisor_infinity_log_effective,actual_divisor_infinity_log_effective,
    actual_rational_point_factors,actual_rational_point_factors] at hh
  simp only [Multiset.map_singleton,Multiset.sum_singleton] at hh
  rw [class_of_rational_point_ideal g c p',class_of_rational_point_ideal g c q,show (actualPointAddClass g c) p'= -(actualPointAddClass g c) p from
    actual_rational_reflected_point_class g c p,map_neg,actual_adelic_affine_prime_pair_comm ((actualRationalPointIdeal g c) q) ((actualRationalPointIdeal g c) p')] at hh
  simp only [AddMonoidHom.neg_apply,neg_neg] at hh
  have h₁ := hInf ((actualRationalPointIdeal g c) p') hP
  have h₂ := hInf ((actualRationalPointIdeal g c) q) hQ
  rw [actual_rational_adelic_x_height g c p' hp',←actual_orbit_card_eq_finrank (K:=ℂ) _ hP,
    actual_rational_nonbranch_orbit g c p' hp',Multiset.card_singleton,Nat.cast_one,one_mul] at h₁
  rw [actual_rational_adelic_x_height g c q hq,←actual_orbit_card_eq_finrank (K:=ℂ) _ hQ,
    actual_rational_nonbranch_orbit g c q hq,Multiset.card_singleton,Nat.cast_one,one_mul] at h₂
  change |-actualOrbitInfinityLog ((actualRationalPointIdeal g c) p')-Height.logHeight₁ p.val.1/2|≤E at h₁
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [(abs_le.mp hh).1,(abs_le.mp h₁).1,(abs_le.mp h₂).1]
  · linarith only [(abs_le.mp hh).2,(abs_le.mp h₁).2,(abs_le.mp h₂).2]
end DotFaltMumford
end

-- FaltActualRationalDiagonalHeight
section
open UniqueFactorizationMonoid
open scoped BigOperators
namespace DotFaltMumford
open DotFaltActualTensorJet DotFaltChordal
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_modeled_rational_diagonal_height (hg : 0<g) (b : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ ℝ)
    (hM : ModelsActualRawPairing g c (-b)) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : (ActualRationalCurvePoints g c)),p.val.2≠0 →
      |b ((actualPointAddClass g c) p) ((actualPointAddClass g c) p)-(g:ℝ)*Height.logHeight₁ p.val.1|≤C := by
  classical
  obtain ⟨C,hC,hClose⟩ := actual_rational_centered_reflected_graph_close g c hg b hM
  refine ⟨C,hC,?_⟩
  intro p hp
  let p' := actualRationalReflectPoint g c p
  have hne : p'≠p := by
    intro he
    have H := congrArg (fun x : (ActualRationalCurvePoints g c) => x.val.2) he
    change -p.val.2=p.val.2 at H
    exact hp (by linarith only [H])
  have hID : (actualRationalPointIdeal g c) p'≠(actualRationalPointIdeal g c) p := (actual_rational_point_ideal_injective g c hg).ne hne
  obtain ⟨S₀,hS₀⟩ := affine_prime_pair_finite_log_support ((actualRationalPointIdeal g c) p') ((actualRationalPointIdeal g c) p)
    (actual_rational_point_ideal_prime g c p') (actual_rational_point_ideal_prime g c p) hID
  let y := p.val.2
  let x := p.val.1
  let S := S₀∪(2*y:ℚ).num.natAbs.factorization.support∪(2*y:ℚ).den.factorization.support∪x.den.factorization.support
  have hS : Function.support (fun n => actualAffinePrimePairFinite n ((actualRationalPointIdeal g c) p') ((actualRationalPointIdeal g c) p))⊆↑S :=
    fun n hn => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hS₀ hn)))
  have hN : (2*y:ℚ).num.natAbs.factorization.support⊆S :=
    fun n hn => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hn))
  have hD : (2*y:ℚ).den.factorization.support⊆S :=
    fun n hn => Finset.mem_union_left _ (Finset.mem_union_right _ hn)
  have hX : x.den.factorization.support⊆S :=
    fun n hn => Finset.mem_union_right _ hn
  have hre := actual_rational_reflected_prime_pair_on_places g c p p hp hp S hS
  have hself := rational_centered_self_reflection_height g c x y hp p.property S hN hD hX
  have h := hClose p p hp hp hne
  have he : actualAdelicAffinePrimePair ((actualRationalPointIdeal g c) p') ((actualRationalPointIdeal g c) p)-
      (Height.logHeight₁ p.val.1+Height.logHeight₁ p.val.1)/2=(g:ℝ)*Height.logHeight₁ p.val.1 := by
    rw [hre]
    dsimp only [x,y] at hself
    linarith only [hself]
  rw [he,abs_sub_comm] at h
  exact h
end DotFaltMumford
end

-- FaltTrimCone
section
open Metric
open scoped RealInnerProductSpace
namespace DotFaltTrim
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem finite_large_of_far_shell_angle (v : ι → E) (S : Set ι)
    (γ : ℝ) (hγ : 1 < γ)
    (hN : ∀ C : ℝ, 0 < C → {z ∈ S | ‖v z‖ < C}.Finite)
    (hfar : ∀ z ∈ S, ∀ w ∈ S, γ ≤ ‖v z‖ → γ * ‖v z‖ ≤ ‖v w‖ →
      ⟪v z, v w⟫ ≤ (3 / 4 : ℝ) * ‖v z‖ * ‖v w‖) :
    {z ∈ S | γ ≤ ‖v z‖}.Finite := by
  classical
  let L : Set ι := {z ∈ S | γ ≤ ‖v z‖}
  let u : ι → E := fun z => ‖v z‖⁻¹ • v z
  have hvpos : ∀ z ∈ L, 0 < ‖v z‖ := fun z hz =>
    (zero_lt_one.trans hγ).trans_le hz.2
  have hu : ∀ z ∈ L, ‖u z‖ = 1 := fun z hz => by
    exact norm_smul_inv_norm (norm_pos_iff.1 (hvpos z hz))
  obtain ⟨T, -, hT, hcov⟩ := (isCompact_sphere (0 : E) 1).finite_cover_balls
    (by norm_num : (0 : ℝ) < 1 / 4)
  let C : E → Set ι := fun c => {z ∈ L | u z ∈ ball c (1 / 4)}
  have hC : ∀ c : E, (C c).Finite := by
    intro c
    by_cases hne : (C c).Nonempty
    · obtain ⟨z, hz⟩ := hne
      have hzL : z ∈ L := hz.1
      apply (hN (γ * ‖v z‖) (mul_pos (zero_lt_one.trans hγ) (hvpos z hzL))).subset
      intro w hw
      have hwL : w ∈ L := hw.1
      refine ⟨hwL.1, ?_⟩
      have hdist : dist (u z) (u w) < 1 / 2 := by
        linarith [dist_triangle_right (u z) (u w) c, mem_ball.1 hz.2, mem_ball.1 hw.2]
      have hinner : (3 / 4 : ℝ) < ⟪u z, u w⟫ := by
        have h := norm_sub_sq_real (u z) (u w)
        rw [hu z hzL, hu w hwL, ← dist_eq_norm] at h
        nlinarith [dist_nonneg (x := u z) (y := u w)]
      simp only [u, real_inner_smul_left, real_inner_smul_right] at hinner
      rw [lt_inv_mul_iff₀ (hvpos w hwL), lt_inv_mul_iff₀ (hvpos z hzL)] at hinner
      by_contra! hwfar
      linarith [hfar z hzL.1 w hwL.1 hzL.2 hwfar]
    · have hempty : C c = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      simp [hempty]
  apply (hT.biUnion (fun c _ => hC c)).subset
  intro z hz
  have hs : u z ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr (hu z hz)
  obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp (hcov hs)
  exact Set.mem_iUnion₂.mpr ⟨c, hc, hz, hzc⟩
theorem finite_of_northcott_far_shell_angle (v : ι → E) (S : Set ι)
    (γ : ℝ) (hγ : 1 < γ)
    (hN : ∀ C : ℝ, 0 < C → {z ∈ S | ‖v z‖ < C}.Finite)
    (hfar : ∀ z ∈ S, ∀ w ∈ S, γ ≤ ‖v z‖ → γ * ‖v z‖ ≤ ‖v w‖ →
      ⟪v z, v w⟫ ≤ (3 / 4 : ℝ) * ‖v z‖ * ‖v w‖) :
    S.Finite := by
  apply ((hN γ (zero_lt_one.trans hγ)).union
    (finite_large_of_far_shell_angle v S γ hγ hN hfar)).subset
  intro z hz
  rcases lt_or_ge ‖v z‖ γ with h | h
  · exact Or.inl ⟨hz, h⟩
  · exact Or.inr ⟨hz, h⟩
end DotFaltTrim
end

-- FaltActualFarAngleConsumer
section
open Polynomial
open scoped RealInnerProductSpace
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_rational_branch_points_finite :
    {p : (ActualRationalCurvePoints g c) | p.val.2=0}.Finite := by
  let f : (ActualRationalCurvePoints g c) → ℚ := fun p => p.val.1
  have h : (f '' {p : (ActualRationalCurvePoints g c) | p.val.2=0}).Finite := by
    apply ((((X:ℚ[X])^(2*g+1)+C (c:ℚ)))).roots.toFinset.finite_toSet.subset
    rintro _ ⟨p,hp,rfl⟩
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots ((monic_X_pow_add_C _ (by omega : 2*g+1≠0)).ne_zero)).mpr
    change ((((X:ℚ[X])^(2*g+1)+C (c:ℚ)))).eval p.val.1=0
    simp only [eval_add,eval_pow,eval_X,eval_C]
    have hP : p.val.2^2=p.val.1^(2*g+1)+(c:ℚ) := p.property
    change p.val.2=0 at hp
    rw [hp,zero_pow (by decide : (2:ℕ)≠0)] at hP
    exact hP.symm
  apply Set.Finite.of_finite_image (f:=f) h
  intro p hp q hq hpq
  exact Subtype.ext (Prod.ext hpq (hp.trans hq.symm))
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_rational_points_finite_of_modeled_far_angle (hg : 0<g) (γ : ℝ) (hγ : 1<γ)
    (hFar : ∀ (b : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ ℝ), (∀ x y,b x y=b y x) → (∀ x,0≤b x x) →
      ModelsActualRawPairing g c (-b) →
      ∀ p q : (ActualRationalCurvePoints g c),p.val.2≠0 → q.val.2≠0 → actualRationalReflectPoint g c p≠q →
        γ≤Real.sqrt (b ((actualPointAddClass g c) p) ((actualPointAddClass g c) p)) →
        γ*Real.sqrt (b ((actualPointAddClass g c) p) ((actualPointAddClass g c) p))≤Real.sqrt (b ((actualPointAddClass g c) q) ((actualPointAddClass g c) q)) →
        b ((actualPointAddClass g c) p) ((actualPointAddClass g c) q)≤(3/4:ℝ)*Real.sqrt (b ((actualPointAddClass g c) p) ((actualPointAddClass g c) p))*Real.sqrt (b ((actualPointAddClass g c) q) ((actualPointAddClass g c) q))) :
    Set.Finite {p : ℚ × ℚ | p.2^2=p.1^(2*g+1)+(c:ℚ)} := by
  letI := actual_affine_class_group_finite_generation g c hg
  obtain ⟨b,hsym,hPSD,hModel,hN⟩ := actual_class_graph_height_northcott g c hg
  obtain ⟨s,f,hf⟩ := FaltTrimPSD.exists_euclidean_of_finite b hsym hPSD
  let Z : Set (ActualRationalCurvePoints g c) := {p | p.val.2≠0}
  let v : (ActualRationalCurvePoints g c) → EuclideanSpace ℝ s := f ∘ (actualPointAddClass g c)
  have hs (p : (ActualRationalCurvePoints g c)) : ‖v p‖=Real.sqrt (b ((actualPointAddClass g c) p) ((actualPointAddClass g c) p)) := by
    change ‖f ((actualPointAddClass g c) p)‖=_
    rw [←hf,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  have hNZ (a : ℝ) (ha : 0<a) : {p∈Z | ‖v p‖<a}.Finite := by
    have hF : ((actualPointAddClass g c) ⁻¹' {x : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) | b x x≤a^2}).Finite :=
      (hN _).preimage ((actual_point_add_class_injective g c hg).injOn)
    apply hF.subset
    intro p hp
    change b ((actualPointAddClass g c) p) ((actualPointAddClass g c) p)≤a^2
    rw [←hf,real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hp.2.le 2
  have hfar (p : (ActualRationalCurvePoints g c)) (hp : p∈Z) (q : (ActualRationalCurvePoints g c)) (hq : q∈Z)
      (ha : γ≤‖v p‖) (hab : γ*‖v p‖≤‖v q‖) :
      ⟪v p,v q⟫≤(3/4:ℝ)*‖v p‖*‖v q‖ := by
    change ⟪f ((actualPointAddClass g c) p),f ((actualPointAddClass g c) q)⟫≤_
    rw [hf,hs,hs]
    by_cases he : actualRationalReflectPoint g c p=q
    · subst q
      rw [actual_rational_reflected_point_class,map_neg]
      exact (neg_nonpos.mpr (hPSD _)).trans (by positivity)
    · rw [hs] at ha
      rw [hs,hs] at hab
      exact hFar b hsym hPSD hModel p q hp hq he ha hab
  have hZ := DotFaltTrim.finite_of_northcott_far_shell_angle v Z γ hγ hNZ hfar
  have hFull := hZ.union (actual_rational_branch_points_finite g c)
  have huniv : (Set.univ : Set (ActualRationalCurvePoints g c)).Finite := hFull.subset (fun p _ => by
    by_cases he : p.val.2=0
    · exact Or.inr he
    · exact Or.inl he)
  apply (huniv.image Subtype.val).subset
  intro p hp
  exact ⟨⟨p,hp⟩,Set.mem_univ _,rfl⟩
end DotFaltMumford
end

-- FaltDerivativeToAngle
section
namespace DotFaltChordal
theorem centered_graph_error_absorbed
    (dL dS m a b : ℝ) (hdL : 0 ≤ dL) (hdS : 0 ≤ dS) (hm : 0 ≤ m)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hbal : dS*b^2 ≤ dL*a^2) (hmul : m^2 ≤ dL*dS) :
    m*(a+b) ≤ 2*(dL*a+dS*b) := by
  have hb : 0 ≤ b := ha.trans hab
  have hh₁ := mul_le_mul_of_nonneg_right hmul (sq_nonneg b)
  have hh₂ := mul_le_mul_of_nonneg_left hbal hdL
  have hh : (m*b)^2 ≤ (dL*a)^2 := by nlinarith only [hh₁,hh₂]
  have hmb := (sq_le_sq₀ (mul_nonneg hm hb) (mul_nonneg hdL ha)).1 hh
  have hma := mul_le_mul_of_nonneg_left hab hm
  nlinarith only [hmb,hma,mul_nonneg hdS hb]
theorem differentiated_height_to_one_witness
    (g : ℕ) {c : ℤ} {x y z w e : ℚ}
    (hp : y^2=x^(2*g+1)+(c:ℚ)) (hq : w^2=z^(2*g+1)+(c:ℚ)) (he : e ≠ 0)
    (dL dS m iL iS a b P lossL lossS gammaArch Γf eArch Ef Kx Kp Kw Kd C17 γ : ℝ)
    (hg : 1 ≤ g) (ha : 1 ≤ a) (hab : a ≤ b)
    (hdL : 0 ≤ dL) (hdS : 0 ≤ dS) (hm : 0 ≤ m)
    (hiL : 0 ≤ iL) (hiS : 0 ≤ iS)
    (hKx : 0 ≤ Kx) (hKp : 0 ≤ Kp) (hKw : 0 ≤ Kw) (hKd : 0 ≤ Kd)
    (hlossL : 0 ≤ lossL) (hlossS : 0 ≤ lossS)
    (hweightL : lossL ≤ Kd*iL) (hweightS : lossS ≤ Kd*iS)
    (hbal : dS*b^2 ≤ dL*a^2) (hmul : m^2 ≤ dL*dS)
    (hx : Height.logHeight₁ x ≤ a^2/g+Kx*a)
    (hz : Height.logHeight₁ z ≤ b^2/g+Kx*b)
    (hΓ : P-Kp*(a+b) ≤ gammaArch+Γf-(Height.logHeight₁ x+Height.logHeight₁ z)/2)
    (hArch : Real.log |(e:ℝ)| ≤
      (dL+m+lossL)/2*Real.log (max 1 |(x:ℝ)|) +
      (dS+m+lossS)/2*Real.log (max 1 |(z:ℝ)|) - m*gammaArch + eArch)
    (hf : -signedFiniteOrder e ≤
      (dL+m+lossL)/2*finitePart x + (dS+m+lossS)/2*finitePart z - m*Γf + Ef)
    (hcost : eArch+Ef ≤ C17*(dL+iL+iS)+C17*dL/γ)
    (hquad : 1/(g:ℝ)+Kx ≤ Kw) :
    -(Kd*Kw/2)*(iL*a^2+iS*b^2)-C17*(dL+iL+iS)-C17*dL/γ ≤
      dL/(2*(g:ℝ))*a^2+dS/(2*(g:ℝ))*b^2 - m*P +
        (Kx/2+2*Kp)*(dL*a+dS*b) := by
  have hg' : (0:ℝ) < g := by exact_mod_cast hg
  have ha0 : 0 ≤ a := by linarith
  have hb1 : 1 ≤ b := ha.trans hab
  have hb0 : 0 ≤ b := ha0.trans hab
  have hAx : Height.logHeight₁ x ≤ Kw*a^2 := by
    have hla : Kx*a ≤ Kx*a^2 := mul_le_mul_of_nonneg_left
      (by nlinarith only [mul_nonneg ha0 (sub_nonneg.mpr ha)]) hKx
    have hh := mul_le_mul_of_nonneg_right hquad (sq_nonneg a)
    have heq : a^2/(g:ℝ) = (1/(g:ℝ))*a^2 := by ring
    nlinarith only [hx,hla,hh,heq]
  have hBz : Height.logHeight₁ z ≤ Kw*b^2 := by
    have hlb : Kx*b ≤ Kx*b^2 := mul_le_mul_of_nonneg_left
      (by nlinarith only [mul_nonneg hb0 (sub_nonneg.mpr hb1)]) hKx
    have hh := mul_le_mul_of_nonneg_right hquad (sq_nonneg b)
    have heq : b^2/(g:ℝ) = (1/(g:ℝ))*b^2 := by ring
    nlinarith only [hz,hlb,hh,heq]
  have hdx := mul_le_mul_of_nonneg_left hx (show 0 ≤ dL/2 by positivity)
  have hdz := mul_le_mul_of_nonneg_left hz (show 0 ≤ dS/2 by positivity)
  have hxl := mul_le_mul hAx hweightL hlossL (show 0 ≤ Kw*a^2 by positivity)
  have hzl := mul_le_mul hBz hweightS hlossS (show 0 ≤ Kw*b^2 by positivity)
  have hΓ' := mul_le_mul_of_nonneg_left hΓ hm
  have herr := mul_le_mul_of_nonneg_left
    (centered_graph_error_absorbed dL dS m a b hdL hdS hm ha0 hab hbal hmul) hKp
  have hprod := differentiated_height_bound_of_local g hp hq he dL dS m lossL lossS
    gammaArch Γf eArch Ef hArch hf
  have hleft : dL/2*(a^2/g+Kx*a) = dL/(2*(g:ℝ))*a^2+(Kx/2)*(dL*a) := by ring
  have hright : dS/2*(b^2/g+Kx*b) = dS/(2*(g:ℝ))*b^2+(Kx/2)*(dS*b) := by ring
  rw [hleft] at hdx
  rw [hright] at hdz
  nlinarith only [hcost,hdx,hdz,hxl,hzl,hΓ',herr,hprod]
end DotFaltChordal
end

-- FaltActualRationalAngleArithmetic
section
open UniqueFactorizationMonoid
open scoped BigOperators
namespace DotFaltMumford
open DotFaltActualTensorJet DotFaltChordal
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1550000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem modeled_rational_roth_distance_close (hg : 0<g) (b : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ ℝ)
    (hM : ModelsActualRawPairing g c (-b)) :
    ∃ C : ℝ,0≤C ∧ ∀ (p q : (ActualRationalCurvePoints g c)),p.val.2≠0 → q.val.2≠0 →
      actualRationalReflectPoint g c p≠q →
      ∃ S₀ : Finset ℕ,∀ S : Finset ℕ,S₀⊆S →
      |-(Real.log (realRothProjectiveDistance g (p.val.1:ℝ) (p.val.2:ℝ) (q.val.1:ℝ) (q.val.2:ℝ))+
        ∑ n∈S,finitePadicDistanceLog g p.val.1 p.val.2 q.val.1 q.val.2 n)-
        (Height.logHeight₁ p.val.1+Height.logHeight₁ q.val.1)/2-b ((actualPointAddClass g c) p) ((actualPointAddClass g c) q)|≤C := by
  obtain ⟨C,hC,hClose⟩ := actual_rational_centered_reflected_graph_close g c hg b hM
  refine ⟨C,hC,?_⟩
  intro p q hp hq hneq
  let p' := actualRationalReflectPoint g c p
  have hne : (actualRationalPointIdeal g c) p'≠(actualRationalPointIdeal g c) q := (actual_rational_point_ideal_injective g c hg).ne hneq
  obtain ⟨S₀,hS₀⟩ := affine_prime_pair_finite_log_support ((actualRationalPointIdeal g c) p') ((actualRationalPointIdeal g c) q)
    (actual_rational_point_ideal_prime g c p') (actual_rational_point_ideal_prime g c q) hne
  refine ⟨S₀,?_⟩
  intro S hS
  rw [←actual_rational_reflected_prime_pair_on_places g c p q hp hq S (fun n hn => hS (hS₀ hn))]
  exact hClose p q hp hq hneq
end DotFaltMumford
end

-- FaltChosenAngularBudget
section
namespace DotFaltAuxiliarySection
theorem narrow_balance_angular_budget (g L S m a b : ℝ)
    (hg : 2 ≤ g) (hL : 0 < L) (hS : 0 < S)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : S*b^2 ≤ L*a^2) (hhi : L*a^2 ≤ (101/100)*S*b^2)
    (hmass : (99/100)*L*S ≤ g*m^2) :
    L*a^2+S*b^2 ≤ (23/16)*g*m*a*b := by
  have hg0 : 0 ≤ g := by linarith
  let W := S*b^2
  let Z := g*m*a*b
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hs : L*a^2+S*b^2 ≤ (201/100)*W := by dsimp [W]; linarith
  have hp := mul_le_mul_of_nonneg_right hmass (show 0 ≤ g*a^2*b^2 by positivity)
  have hh := mul_le_mul_of_nonneg_right hg (show 0 ≤ L*a^2*(S*b^2) by positivity)
  have hh' := mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 99/100 by norm_num)
  have hw := mul_le_mul_of_nonneg_right hlo hW
  have hzsq : (198/100)*W^2 ≤ Z^2 := by dsimp [W,Z] at *; nlinarith only [hp,hh',hw]
  have hsq : ((201/100)*W)^2 ≤ ((23/16)*Z)^2 := by
    nlinarith only [hzsq, sq_nonneg W]
  have hcomp := (sq_le_sq₀ (show 0 ≤ (201/100)*W by positivity)
    (show 0 ≤ (23/16)*Z by positivity)).1 hsq
  exact hs.trans (by dsimp [Z] at hcomp ⊢; convert hcomp using 1 <;> ring)
theorem chosenJet_near_maximal_multiplicity (g u v q t n : ℕ)
    (hg : 1 ≤ g) (hu : 1 ≤ u) (hv : 1 ≤ v) (hq : 1 ≤ q)
    (hn : 500*g ≤ n)
    (hacc : (199/200 : ℝ) ≤ ((t:ℝ)/q)^2) :
    let L := chosenJetFirst g u q n
    let S := chosenJetSecond g v q n
    let m := chosenJetMultiplicity u v t n
    (99/100 : ℝ)*(L:ℝ)*(S:ℝ) ≤ (g:ℝ)*(m:ℝ)^2 := by
  intro L S m
  let D : ℝ := (g:ℝ)*u^2*q*n
  let E : ℝ := (v:ℝ)^2*q*n
  have hg0 : 0 < g := by omega
  have hu0 : 0 < u := by omega
  have hv0 : 0 < v := by omega
  have hq0 : 0 < q := by omega
  have hDpos : 0 < g*u^2*q := by positivity
  have hEpos : 0 < v^2*q := by positivity
  have hDnat := hn.trans (Nat.le_mul_of_pos_left n hDpos)
  have hEnat := hn.trans (Nat.le_mul_of_pos_left n hEpos)
  have hD : 500*(g:ℝ) ≤ D := by dsimp [D]; exact_mod_cast hDnat
  have hE : 500*(g:ℝ) ≤ E := by dsimp [E]; exact_mod_cast hEnat
  have hDL : (L:ℝ) = D+g-1 := by
    dsimp [L,D,chosenJetFirst]
    push_cast [Nat.cast_sub hg]
    ring
  have hES : (S:ℝ) = E+g-1 := by
    dsimp [S,E,chosenJetSecond]
    push_cast [Nat.cast_sub hg]
    ring
  have hL : (L:ℝ) ≤ (501/500)*D := by rw [hDL]; linarith
  have hS : (S:ℝ) ≤ (501/500)*E := by rw [hES]; linarith
  have hde : 0 ≤ D*E := by dsimp [D,E]; positivity
  have hprod := mul_le_mul hL hS (show 0 ≤ (S:ℝ) by positivity)
    (show 0 ≤ (501/500)*D by dsimp [D]; positivity)
  have hqR : (q:ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hrel : (g:ℝ)*(m:ℝ)^2 = ((t:ℝ)/q)^2*(D*E) := by
    dsimp [m,D,E,chosenJetMultiplicity]
    push_cast
    field_simp [hqR] <;> ring
  rw [hrel]
  have hx := mul_le_mul_of_nonneg_right hacc hde
  nlinarith only [hprod,hx,hde]
end DotFaltAuxiliarySection
end

-- FaltJetParameterDensity
section
namespace DotFaltAuxiliarySection
theorem exists_pos_nat_ratio_btwn (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ a < (u:ℝ)/v ∧ (u:ℝ)/v < b := by
  obtain ⟨r,har,hrb⟩ := exists_rat_btwn hab
  have hr : (0:ℝ) < (r:ℝ) := ha.trans_lt har
  have hr' : (0:ℚ) < r := by exact_mod_cast hr
  have hn : 0 < r.num := Rat.num_pos.mpr hr'
  have hv : 0 < r.den := r.den_pos
  have hu : 0 < r.num.toNat := by omega
  have he : (r:ℝ) = (r.num.toNat:ℝ)/r.den := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hn.le).symm
  rw [he] at har hrb
  exact ⟨_,_,hu,hv,har,hrb⟩
theorem exists_multiplicity_fraction (a b : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) :
    ∃ t q : ℕ, 0 < t ∧ t < q ∧
      a < ((t:ℝ)/q)^2 ∧ ((t:ℝ)/q)^2 < b := by
  have hbs : 0 ≤ b := ha.trans hab.le
  have hs : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha hab
  obtain ⟨t,q,ht,hq,hl,hu⟩ :=
    exists_pos_nat_ratio_btwn (Real.sqrt a) (Real.sqrt b) (Real.sqrt_nonneg _) hs
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hbs' : Real.sqrt b ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hb
  have htq : (t:ℝ)/q < 1 := hu.trans_le hbs'
  have htqr : (t:ℝ) < q := by simpa using (div_lt_iff₀ hqr).mp htq
  have hlo := mul_self_lt_mul_self (Real.sqrt_nonneg a) hl
  have hup := mul_self_lt_mul_self (show 0 ≤ (t:ℝ)/q by positivity) hu
  rw [← sq, ← sq, Real.sq_sqrt ha] at hlo
  rw [← sq, ← sq, Real.sq_sqrt hbs] at hup
  exact ⟨t,q,ht,by exact_mod_cast htqr,hlo,hup⟩
theorem exists_balanced_lattice_directions
    (a b lo hi : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hlo : 0 ≤ lo) (hgap : lo < hi) (g : ℕ) (hg : 0 < g) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
      lo*((v:ℝ)^2*b^2) < (g:ℝ)*(u:ℝ)^2*a^2 ∧
      (g:ℝ)*(u:ℝ)^2*a^2 < hi*((v:ℝ)^2*b^2) := by
  let K : ℝ := (g:ℝ)*a^2
  have hK : 0 < K := by
    have hg' : (0:ℝ) < g := by exact_mod_cast hg
    dsimp [K]; positivity
  let L := lo*b^2/K
  let U := hi*b^2/K
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hU : L < U := by dsimp [L, U]; gcongr
  obtain ⟨u,v,hu,hv,hl,hh⟩ :=
    exists_pos_nat_ratio_btwn (Real.sqrt L) (Real.sqrt U) (Real.sqrt_nonneg _)
      (Real.sqrt_lt_sqrt hL hU)
  have hvr : (0:ℝ) < v := by exact_mod_cast hv
  have hvr' : (0:ℝ) < (v:ℝ)^2 := by positivity
  have hlow := mul_self_lt_mul_self (Real.sqrt_nonneg L) hl
  have hhigh := mul_self_lt_mul_self (show 0 ≤ (u:ℝ)/v by positivity) hh
  rw [← sq, ← sq, Real.sq_sqrt hL, div_pow] at hlow
  rw [← sq, ← sq, Real.sq_sqrt (hL.trans hU.le), div_pow] at hhigh
  have h₁ := (lt_div_iff₀ hvr').mp hlow
  have h₂ := (div_lt_iff₀ hvr').mp hhigh
  dsimp [L, U] at h₁ h₂
  rw [div_mul_eq_mul_div] at h₁ h₂
  have h₁' := (div_lt_iff₀ hK).mp h₁
  have h₂' := (lt_div_iff₀ hK).mp h₂
  dsimp [K] at h₁' h₂'
  refine ⟨u,v,hu,hv,?_,?_⟩ <;> nlinarith
theorem chosenJet_balance_offsets (a b lo hi : ℝ) (g u v q N : ℕ)
    (hq : 0 < q)
    (hl : lo*((v:ℝ)^2*b^2) < (g:ℝ)*(u:ℝ)^2*a^2)
    (hh : (g:ℝ)*(u:ℝ)^2*a^2 < hi*((v:ℝ)^2*b^2)) :
    ∃ n : ℕ, N < n ∧
      lo*((chosenJetSecond g v q n : ℝ)*b^2) <
        (chosenJetFirst g u q n : ℝ)*a^2 ∧
      (chosenJetFirst g u q n : ℝ)*a^2 <
        hi*((chosenJetSecond g v q n : ℝ)*b^2) := by
  let A := (g:ℝ)*(u:ℝ)^2*a^2
  let B := (v:ℝ)^2*b^2
  let s : ℝ := ((g-1 : ℕ):ℝ)
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have h₁ : 0 < (A-lo*B)*(q:ℝ) := mul_pos (sub_pos.mpr hl) hqr
  have h₂ : 0 < (hi*B-A)*(q:ℝ) := mul_pos (sub_pos.mpr hh) hqr
  obtain ⟨n,hn⟩ := exists_nat_gt
    (max (N:ℝ) (max ((lo*b^2*s-a^2*s)/((A-lo*B)*(q:ℝ)))
      ((a^2*s-hi*b^2*s)/((hi*B-A)*(q:ℝ)))))
  have hN : (N:ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn₁ := (div_lt_iff₀ h₁).mp ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hn))
  have hn₂ := (div_lt_iff₀ h₂).mp ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hn))
  refine ⟨n,by exact_mod_cast hN,?_⟩
  dsimp [A,B,s] at hn₁ hn₂
  unfold chosenJetFirst chosenJetSecond
  push_cast
  constructor <;> nlinarith
theorem exists_chosenJet_balanced_parameters
    (a b lo hi α β : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hlo : 0 ≤ lo) (hgap : lo < hi)
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1)
    (g N : ℕ) (hg : 1 ≤ g) :
    ∃ u v t q n : ℕ, 0 < u ∧ 0 < v ∧ 0 < t ∧ t < q ∧ N < n ∧ g ≤ n ∧
      α < ((t:ℝ)/q)^2 ∧ ((t:ℝ)/q)^2 < β ∧
      lo*((chosenJetSecond g v q n : ℝ)*b^2) <
        (chosenJetFirst g u q n : ℝ)*a^2 ∧
      (chosenJetFirst g u q n : ℝ)*a^2 <
        hi*((chosenJetSecond g v q n : ℝ)*b^2) := by
  obtain ⟨t,q,ht,htq,h₁,h₂⟩ := exists_multiplicity_fraction α β hα hαβ hβ
  obtain ⟨u,v,hu,hv,hl,hh⟩ :=
    exists_balanced_lattice_directions a b lo hi ha hb hlo hgap g hg
  obtain ⟨n,hn,hnl,hnh⟩ :=
    chosenJet_balance_offsets a b lo hi g u v q (max g N) (by omega) hl hh
  exact ⟨u,v,t,q,n,hu,hv,ht,htq,(le_max_right _ _).trans_lt hn,
    ((le_max_left _ _).trans_lt hn).le,h₁,h₂,hnl,hnh⟩
end DotFaltAuxiliarySection
end

-- FaltFixedRothParameters
section
namespace DotFaltChosenRoth
open DotFaltAuxiliarySection
theorem exists_fixed_multiplicity_roth_parameters
    (g : ℕ) (hg : 2 ≤ g) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hsep : 4*(g:ℝ)*a^2 ≤ b^2) :
    ∃ u v n : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ g ≤ n ∧ v*400 ≤ 399*u ∧
      399*v ≤ g*u*400 ∧
      let dL := chosenJetFirst g u 400 n
      let dS := chosenJetSecond g v 400 n
      let m := chosenJetMultiplicity u v 399 n
      0 < dS ∧ dS ≤ dL ∧ m ≤ dL ∧
      2*g+1 ≤ dL+m ∧ 2*g+1 ≤ dS+m ∧
      (dL:ℝ)*a^2 ≤ 3*(dS:ℝ)*b^2 ∧ (dS:ℝ)*b^2 ≤ dL*a^2 ∧
      (dL:ℝ)*a^2 + (dS:ℝ)*b^2 ≤ (23/16)*(g:ℝ)*(m:ℝ)*a*b := by
  have hg0 : 0 < g := by omega
  have hg1 : 1 ≤ g := by omega
  obtain ⟨u,v,hu,hv,hl,hh⟩ :=
    exists_balanced_lattice_directions a b 1 (101/100) ha hb (by norm_num) (by norm_num) g hg0
  obtain ⟨n,hn,hlo,hhi⟩ := chosenJet_balance_offsets a b 1 (101/100)
    g u v 400 (500*g) (by norm_num) hl hh
  have hl' : (v:ℝ)^2*b^2 < (g:ℝ)*(u:ℝ)^2*a^2 := by simpa only [one_mul] using hl
  have hvr : (0:ℝ) ≤ v := by positivity
  have hur : (0:ℝ) ≤ u := by positivity
  have hga : 0 < (g:ℝ)*a^2 := by
    have : (0:ℝ) < g := by exact_mod_cast hg0
    positivity
  have hs := mul_le_mul_of_nonneg_left hsep (sq_nonneg (v:ℝ))
  have hs' : ((2:ℝ)*v)^2*((g:ℝ)*a^2) < (u:ℝ)^2*((g:ℝ)*a^2) := by
    nlinarith only [hl',hs]
  have huvR : (2:ℝ)*v < u := (sq_lt_sq₀ (by positivity) hur).1 (by
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right h hga.le)) hs')
  have huv : 2*v < u := by exact_mod_cast huvR
  have hsmall : v*400 ≤ 399*u := by omega
  have hgu : u ≤ g*u := by simpa using Nat.mul_le_mul_right u hg1
  have hlarge : 399*v ≤ g*u*400 := by omega
  have hn' : 500*g ≤ n := hn.le
  have hgn : g ≤ n := by omega
  have hDL0 : 0 < g*u^2*400 := by positivity
  have hDS0 : 0 < v^2*400 := by positivity
  let dL := chosenJetFirst g u 400 n
  let dS := chosenJetSecond g v 400 n
  let m := chosenJetMultiplicity u v 399 n
  have hDL : n ≤ g*u^2*400*n := Nat.le_mul_of_pos_left _ hDL0
  have hDS : n ≤ v^2*400*n := Nat.le_mul_of_pos_left _ hDS0
  have hdS : 0 < dS := by dsimp [dS,chosenJetSecond]; omega
  have hvu : v ≤ u := by omega
  have hbase : v^2*400 ≤ g*u^2*400 := calc
    v^2*400 ≤ u^2*400 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hvu _)
    _ ≤ g*u^2*400 := Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_right (u^2) hg1)
  have hSL : dS ≤ dL := by
    dsimp [dS,dL,chosenJetFirst,chosenJetSecond]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right n hbase) _
  have hmL : m ≤ dL := by
    dsimp [m,dL,chosenJetMultiplicity,chosenJetFirst]
    have hmul := Nat.mul_le_mul_right n (Nat.mul_le_mul_left u hlarge)
    have hmul' : 399*u*v*n ≤ g*u^2*400*n := by
      convert hmul using 1 <;> ring
    omega
  have hA : 2*g+1 ≤ dL+m := by dsimp [dL,chosenJetFirst]; omega
  have hB : 2*g+1 ≤ dS+m := by dsimp [dS,chosenJetSecond]; omega
  have hlow : (dS:ℝ)*b^2 ≤ dL*a^2 := by
    simpa only [one_mul] using hlo.le
  have hhigh : (dL:ℝ)*a^2 ≤ (101/100)*(dS:ℝ)*b^2 := by
    simpa only [mul_assoc] using hhi.le
  have hmass : (99/100 : ℝ)*(dL:ℝ)*(dS:ℝ) ≤ (g:ℝ)*(m:ℝ)^2 :=
    chosenJet_near_maximal_multiplicity g u v 400 399 n hg1 hu hv (by norm_num) hn'
      (by norm_num)
  have hangle := narrow_balance_angular_budget g dL dS m a b (by exact_mod_cast hg)
    (by have hdL := hdS.trans_le hSL; exact_mod_cast hdL) (by exact_mod_cast hdS)
    (by positivity) ha.le hb.le hlow (by simpa only [mul_assoc] using hhigh) hmass
  refine ⟨u,v,n,hu,hv,hgn,hsmall,hlarge,hdS,hSL,hmL,hA,hB,?_,hlow,hangle⟩
  nlinarith only [hhigh, show 0 ≤ (dS:ℝ)*b^2 by positivity]
end DotFaltChosenRoth
end

-- FaltActualRothNumericComparisons
section
namespace DotFaltMumford
open DotFaltActualTensorJet DotFaltChordal DotFaltChosenRoth
open scoped BigOperators
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem rational_roth_numeric_height_comparisons (hg : 2≤g) (b : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ ℝ)
    (hPSD : ∀ x,0≤b x x) (hM : ModelsActualRawPairing g c (-b)) :
    ∃ γ Kx Kp : ℝ,1<γ ∧ 0≤Kx ∧ 0≤Kp ∧
      ∀ (p q : (ActualRationalCurvePoints g c)), p.val.2≠0 → q.val.2≠0 → actualRationalReflectPoint g c p≠q →
      let a := Real.sqrt (b ((actualPointAddClass g c) p) ((actualPointAddClass g c) p))
      let t := Real.sqrt (b ((actualPointAddClass g c) q) ((actualPointAddClass g c) q))
      γ≤a → γ*a≤t →
      a^2/(2*(g:ℝ))≤Height.logHeight₁ p.val.1 ∧
      t^2/(2*(g:ℝ))≤Height.logHeight₁ q.val.1 ∧
      Height.logHeight₁ p.val.1≤a^2/(g:ℝ)+Kx*a ∧
      Height.logHeight₁ q.val.1≤t^2/(g:ℝ)+Kx*t ∧
      4*(g:ℝ)*a^2≤t^2 ∧
      ∃ S₀ : Finset ℕ,∀ S : Finset ℕ,S₀⊆S →
        b ((actualPointAddClass g c) p) ((actualPointAddClass g c) q)-Kp*(a+t)≤
          -(Real.log (realRothProjectiveDistance g (p.val.1:ℝ) (p.val.2:ℝ) (q.val.1:ℝ) (q.val.2:ℝ))+
            ∑ n∈S,finitePadicDistanceLog g p.val.1 p.val.2 q.val.1 q.val.2 n)-
          (Height.logHeight₁ p.val.1+Height.logHeight₁ q.val.1)/2 := by
  have hg₀ : 0<g := by omega
  have hgR : 0<(g:ℝ) := by exact_mod_cast hg₀
  obtain ⟨C,hC,hDiag⟩ := actual_modeled_rational_diagonal_height g c hg₀ b hM
  obtain ⟨D,hD,hPair⟩ := modeled_rational_roth_distance_close g c hg₀ b hM
  let γ := 2+Real.sqrt (2*C)+Real.sqrt (4*(g:ℝ))
  have hγ : 1<γ := by dsimp [γ]; linarith only [Real.sqrt_nonneg (2*C),Real.sqrt_nonneg (4*(g:ℝ))]
  have hγC : Real.sqrt (2*C)≤γ := by dsimp [γ]; linarith only [Real.sqrt_nonneg (4*(g:ℝ))]
  have hγg : Real.sqrt (4*(g:ℝ))≤γ := by dsimp [γ]; linarith only [Real.sqrt_nonneg (2*C)]
  refine ⟨γ,C/(g:ℝ),D,hγ,div_nonneg hC hgR.le,hD,?_⟩
  intro p q hp hq hne
  dsimp only
  let a := Real.sqrt (b ((actualPointAddClass g c) p) ((actualPointAddClass g c) p))
  let t := Real.sqrt (b ((actualPointAddClass g c) q) ((actualPointAddClass g c) q))
  intro ha ht
  have ha₁ : 1≤a := hγ.le.trans ha
  have ha₀ : 0≤a := by linarith
  have hat : a≤t := by
    exact (le_mul_of_one_le_left ha₀ hγ.le).trans ht
  have ht₁ : 1≤t := ha₁.trans hat
  have ht₀ : 0≤t := ha₀.trans hat
  have hBound (r : (ActualRationalCurvePoints g c)) (hr : r.val.2≠0) (x : ℝ) (hx : x=Real.sqrt (b ((actualPointAddClass g c) r) ((actualPointAddClass g c) r)))
      (hxγ : γ≤x) :
      x^2/(2*(g:ℝ))≤Height.logHeight₁ r.val.1 ∧
      Height.logHeight₁ r.val.1≤x^2/(g:ℝ)+(C/(g:ℝ))*x := by
    have hSq : x^2=b ((actualPointAddClass g c) r) ((actualPointAddClass g c) r) := by rw [hx,Real.sq_sqrt (hPSD _)]
    have hh := abs_le.mp (hDiag r hr)
    rw [←hSq] at hh
    have hS := pow_le_pow_left₀ (Real.sqrt_nonneg (2*C)) (hγC.trans hxγ) 2
    rw [Real.sq_sqrt (by positivity)] at hS
    have hx₁ : 1≤x := hγ.le.trans hxγ
    constructor
    · apply (div_le_iff₀ (by positivity : 0<2*(g:ℝ))).mpr
      nlinarith only [hh.2,hS]
    · rw [div_mul_eq_mul_div,←add_div,le_div_iff₀ hgR]
      nlinarith only [hh.1,mul_le_mul_of_nonneg_left hx₁ hC]
  obtain ⟨hpL,hpU⟩ := hBound p hp a rfl ha
  obtain ⟨hqL,hqU⟩ := hBound q hq t rfl (ha.trans hat)
  have hsep : 4*(g:ℝ)*a^2≤t^2 := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg (4*(g:ℝ)))
      hγg 2
    rw [Real.sq_sqrt (by positivity)] at hh
    have hh' := pow_le_pow_left₀ (mul_nonneg (by linarith only [hγ]) ha₀) ht 2
    rw [mul_pow] at hh'
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg a)).trans hh'
  obtain ⟨S₀,hS⟩ := hPair p q hp hq hne
  refine ⟨hpL,hqL,hpU,hqU,hsep,S₀,?_⟩
  intro S hSS
  have hh := (abs_le.mp (hS S hSS)).1
  have he : D≤D*(a+t) := le_mul_of_one_le_right hD (by linarith only [ha₁,ht₀])
  linarith only [hh,he]
end DotFaltMumford
end

-- FaltArchWeightedColumnMass
section
namespace DotFaltArchRootMass
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltAuxiliarySection
open scoped BigOperators
variable {R : Type*} [CommRing R]
theorem weighted_columnMass_bound {g A B : ℕ} (w : NumeratorColumn g A B → ℤ)
    (ν : RingSeminorm R) (U V : ℝ) (hU : 1≤U) (hV : 1≤V)
    (hν : ν 1≤1) (hc : ∀ c : ℤ, ν (c:R)≤|(c:ℝ)|)
    (z : Fin 4 → R)
    (hz₀ : ν (z 0)≤U^2) (hz₁ : ν (z 1)≤U^(2*g+1))
    (hz₂ : ν (z 2)≤V^2) (hz₃ : ν (z 3)≤V^(2*g+1)) :
    ν (evalFour z (freeColumnNumerator w))≤columnMass (freeColumnNumerator w)*(U^A*V^B) := by
  let P := freeColumnNumerator w
  rw [evalFour_support,columnMass,Finset.sum_mul]
  let f := fun a : Fin 4 →₀ ℕ => (P.coeff a : R)*z 0^(a 0)*z 1^(a 1)*z 2^(a 2)*z 3^(a 3)
  have hsum (s : Finset (Fin 4 →₀ ℕ)) : ν (∑ a ∈ s, f a)≤∑ a ∈ s,ν (f a) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s h ih =>
      rw [Finset.sum_insert h,Finset.sum_insert h]
      exact (map_add_le_add ν _ _).trans (add_le_add (le_refl _) ih)
  change ν (∑ a ∈ P.support, f a)≤_
  refine (hsum P.support).trans (Finset.sum_le_sum ?_)
  intro a ha
  obtain ⟨h₁,h₂⟩ := freeColumnNumerator_support w
  have hA := h₁ a ha
  have hB := h₂ a ha
  rw [exponentWeight,Fin.sum_univ_four] at hA hB
  change 2*a 0+(2*g+1)*a 1+0*a 2+0*a 3≤A at hA
  change 0*a 0+0*a 1+2*a 2+(2*g+1)*a 3≤B at hB
  simp only [zero_mul,zero_add,add_zero] at hA hB
  have hp (q : R) (L : ℝ) (hq : ν q≤L) (n : ℕ) : ν (q^n)≤L^n :=
    (map_pow_le_pow' hν _ _).trans (pow_le_pow_left₀ (apply_nonneg _ _) hq _)
  have hm {q q' : R} {C D : ℝ} (hq : ν q≤C) (hq' : ν q'≤D) : ν (q*q')≤C*D :=
    (map_mul_le_mul ν _ _).trans (mul_le_mul hq hq' (apply_nonneg _ _) ((apply_nonneg _ _).trans hq))
  have hh := hm (hm (hm (hm (hc (P.coeff a)) (hp _ _ hz₀ (a 0)))
    (hp _ _ hz₁ (a 1))) (hp _ _ hz₂ (a 2))) (hp _ _ hz₃ (a 3))
  change ν (f a)≤_
  refine hh.trans ?_
  have hprod : (|(P.coeff a:ℝ)| * (U^2)^(a 0) * (U^(2*g+1))^(a 1) *
      (V^2)^(a 2) * (V^(2*g+1))^(a 3)) =
      |(P.coeff a:ℝ)| * (U^(2*a 0+(2*g+1)*a 1)*V^(2*a 2+(2*g+1)*a 3)) := by
    simp only [←pow_mul]
    rw [pow_add,pow_add]
    ring
  rw [hprod]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_right₀ hU hA) (pow_le_pow_right₀ hV hB)
      (pow_nonneg (zero_le_one.trans hV) _) (pow_nonneg (zero_le_one.trans hU) _)) (abs_nonneg _)
end DotFaltArchRootMass
end

-- FaltArchScaledCoefficientMass
section
namespace DotFaltArchRootMass
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltAuxiliarySection DotFaltRothLeadingCoefficient
theorem raw_scaled_coefficient_mass {g A B : ℕ} (w : NumeratorColumn g A B → ℤ)
    (r s : ℝ) (hr : 0<r) (hs : 0<s) (J : Fin 2 →₀ ℕ)
    (L R : ℝ) (hL : 1≤L) (hR : 1≤R) (a b : ℝ) (z : Fin 4 → ℝ)
    (h : let ν := realRectMass r s hr.le hs.le (J 0) (J 1)
      let q := scaledNestedAffine (2*g+1) a b z
      ν (q 0)≤L^2 ∧ ν (q 1)≤L^(2*g+1) ∧
        ν (q 2)≤R^2 ∧ ν (q 3)≤R^(2*g+1)) :
    ‖a^(J 0)*b^(J 1)*MvPowerSeries.coeff J (rawMixedSeries (2*g+1) z (freeColumnNumerator w))‖ *
      (r^(J 0)*s^(J 1)) ≤ columnMass (freeColumnNumerator w)*(L^A*R^B) := by
  let ν := realRectMass r s hr.le hs.le (J 0) (J 1)
  let q := scaledNestedAffine (2*g+1) a b z
  have hν : ν 1≤1 := (realRectMass_one ..).le
  have hc (k : ℤ) : ν (k:PowerSeries (PowerSeries ℝ))≤|(k:ℝ)| := by
    let e : ℝ →+* PowerSeries (PowerSeries ℝ) := PowerSeries.C.comp PowerSeries.C
    rw [←map_intCast e]
    change realRectMass r s hr.le hs.le (J 0) (J 1) (PowerSeries.C (PowerSeries.C (k:ℝ)))≤_
    unfold realRectMass
    rw [finiteSeriesSeminorm_C]
    unfold realInnerMass
    rw [finiteSeriesSeminorm_C]
    exact (Real.norm_eq_abs _).le
  have hpoly := weighted_columnMass_bound w ν L R hL hR hν hc q h.1 h.2.1 h.2.2.1 h.2.2.2
  have hcoef := (realRectMass_coefficient r s hr.le hs.le
    (evalFour q (freeColumnNumerator w)) (J 0) (J 1)).trans hpoly
  rw [←scaledNestedAffine_coeff]
  rw [flattenTwo_coeff]
  simpa only [mul_assoc] using hcoef
end DotFaltArchRootMass
end

-- FaltArchInverseLinearMass
section
namespace DotFaltPowerSeriesMass
open PowerSeries DotFaltIntegralJet
private theorem inverse_linear_coeff (b : ℝ) (n : ℕ) :
    coeff n (invOfUnit (1+C b*X : PowerSeries ℝ) 1)=(-b)^n := by
  let F := invOfUnit (1+C b*X : PowerSeries ℝ) 1
  have hmul : (1+C b*X)*F=1 := mul_invOfUnit _ _ (by simp)
  induction n with
  | zero => simp [F,coeff_zero_eq_constantCoeff,constantCoeff_invOfUnit]
  | succ n ih =>
    have h := congrArg (coeff (R:=ℝ) (n+1)) hmul
    rw [add_mul,one_mul,mul_assoc, map_add,coeff_C_mul,coeff_succ_X_mul,coeff_one,
      ite_eq_right (Nat.succ_ne_zero n)] at h
    rw [pow_succ]
    change coeff (n+1) F=(-b)^n * -b
    linarith only [h, congrArg (fun v : ℝ => b*v) ih]
theorem inverse_linear_mass (b r : ℝ) (hr : 0≤r) (hbr : |b| * r<1) :
    let F := invOfUnit (1+C b*X : PowerSeries ℝ) 1
    FiniteMass r F ∧ mass r F=(1 - |b| * r)⁻¹ := by
  intro F
  have hn : 0≤|b| * r := by positivity
  have h := hasSum_geometric_of_lt_one hn hbr
  have he : weightedTerm r F = fun n => (|b| * r)^n := by
    funext n
    unfold weightedTerm F
    rw [inverse_linear_coeff,norm_pow,norm_neg,Real.norm_eq_abs,mul_pow]
  unfold FiniteMass mass
  rw [he]
  exact ⟨h.summable,h.tsum_eq⟩
end DotFaltPowerSeriesMass
end

-- FaltArchRealReciprocalArcMass
section
namespace DotFaltPowerSeriesMass
open PowerSeries DotFaltIntegralJet DotFaltAuxiliarySection
theorem recip_arc_unscaled_mass (g : ℕ) (c u v r : ℝ) (hr : 0<r)
    (hsmall : |4*(recipH g c u)^(2*g+1)| * r≤1/4)
    (hj : r * |(recipH g c u)^(2*g)| * ((2*g+1:ℕ):ℝ) * (5/4:ℝ)^(2*g)≤1/8) :
    (FiniteMass r (recipArcU g c u) ∧ mass r (recipArcU g c u)≤|u| * (4/3)) ∧
    (FiniteMass r (recipArcV g c u v) ∧ mass r (recipArcV g c u v)≤
      |v| * 2 * (4/3)^(g+1)) := by
  let h := recipH g c u
  let b := 4*h^(2*g+1)
  let F := recipArcA g c u
  have hsmall' : |b| * r≤1/4 := hsmall
  have hI := inverse_linear_mass b r hr.le (hsmall'.trans_lt (by norm_num))
  have iF : FiniteMass r (recipArcAi g c u) := hI.1
  have iM : mass r (recipArcAi g c u) ≤ 4/3 := by
    change mass r (invOfUnit (1+C b*X) 1)≤_
    rw [hI.2]
    exact (inv_le_inv₀ (by linarith) (by norm_num : (0:ℝ)<3/4)).2 (by linarith) |>.trans_eq (by norm_num)
  have hC := finiteMass_C r b
  have hX := finiteMass_X (R:=ℝ) r
  obtain ⟨hf₁,hm₁⟩ := mul_bound hr.le _ _ hC.1 hX.1
  obtain ⟨hf₀,hm₀⟩ := add_bound hr.le _ _ (finiteMass_C r (1:ℝ)).1 hf₁
  have hf : FiniteMass r F := by simpa [F,recipArcA,b,h,map_one] using hf₀
  have hm : mass r F≤5/4 := by
    change mass r (1+C b*X)≤_
    rw [hC.2,hX.2,Real.norm_eq_abs] at hm₁
    simpa only [map_one] using hm₀.trans (by
      rw [(finiteMass_C r (1:ℝ)).2,norm_one]
      linarith)
  have h₁ : mass r (1 : PowerSeries ℝ)≤5/4 := by
    simpa [map_one] using le_trans
      (le_of_eq (finiteMass_C r (1:ℝ)).2) (by norm_num : ‖(1:ℝ)‖≤5/4)
  obtain ⟨sF,sM⟩ := secant_mass_bound hr.le (by norm_num : 0≤(5/4:ℝ))
    (2*g+1) F 1 hf (by simpa [map_one] using (finiteMass_C r (1:ℝ)).1) hm h₁
  have ch := finiteMass_C r (h^(2*g))
  obtain ⟨pF,pM⟩ := mul_bound hr.le _ _ hX.1 ch.1
  obtain ⟨jF,jM⟩ := mul_bound hr.le _ _ pF sF
  have jF' : FiniteMass r (recipArcJ g c u) := jF
  have jM' : mass r (recipArcJ g c u) ≤ 1/8 := by
    rw [hX.2,ch.2,Real.norm_eq_abs] at pM
    refine jM.trans ((mul_le_mul pM sM (mass_nonneg hr.le _) (by positivity)).trans ?_)
    rw [show 2*g+1-1=2*g by omega]
    simpa only [mul_assoc] using hj
  have q := real_signed_root_mass _ (mass_nonneg hr.le _) jM'
  have hs := subst_bound r hr (signedCatalanRoot : PowerSeries ℝ) (recipArcJ g c u)
    (by simp [recipArcJ]) jF' q.1
  have qM : mass r (recipArcQ g c u)≤2 := hs.2.trans q.2
  obtain ⟨uF,uM⟩ := mul_bound hr.le _ _ (finiteMass_C r u).1 iF
  obtain ⟨vF,vM⟩ := mul_bound hr.le _ _ (finiteMass_C r v).1 hs.1
  have ip := pow_bound hr.le _ iF (g+1)
  obtain ⟨wF,wM⟩ := mul_bound hr.le _ _ vF ip.1
  refine ⟨⟨uF,?_⟩,⟨wF,?_⟩⟩
  · rw [(finiteMass_C r u).2,Real.norm_eq_abs] at uM
    exact uM.trans (mul_le_mul_of_nonneg_left iM (abs_nonneg _))
  · rw [(finiteMass_C r v).2,Real.norm_eq_abs] at vM
    exact wM.trans (mul_le_mul (vM.trans (mul_le_mul_of_nonneg_left qM (abs_nonneg _)))
      (ip.2.trans (pow_le_pow_left₀ (mass_nonneg hr.le _) iM _)) (mass_nonneg hr.le _) (by positivity))
end DotFaltPowerSeriesMass
end

-- FaltArchReciprocalRawNorm
section
namespace DotFaltArchRootMass
theorem reciprocal_raw_norm_squared (a b x z H K f V : ℝ) (k l : ℕ)
    (ha : a^2*x=H) (hb : b^2*z=K) (hH : 3/4≤H) (hK : 3/4≤K)
    (hv : |a^k*b^l*f|≤V) :
    |f|^2≤V^2*(4/3)^(k+l)*|x|^k*|z|^l := by
  have hx : |a|^2*|x|=H := by
    have h := congrArg abs ha
    rwa [abs_mul,abs_pow,abs_of_nonneg (by linarith : 0≤H)] at h
  have hz : |b|^2*|z|=K := by
    have h := congrArg abs hb
    rwa [abs_mul,abs_pow,abs_of_nonneg (by linarith : 0≤K)] at h
  have hp := pow_le_pow_left₀ (abs_nonneg _) hv 2
  simp only [abs_mul,abs_pow,mul_pow] at hp
  have hmul := mul_le_mul_of_nonneg_right hp
    (mul_nonneg (pow_nonneg (abs_nonneg x) k) (pow_nonneg (abs_nonneg z) l))
  have hEq : ((|a|^k)^2 * (|b|^l)^2 * |f|^2) * (|x|^k * |z|^l) =
      H^k*K^l*|f|^2 := by
    rw [←hx,←hz,mul_pow,mul_pow]
    simp only [←pow_mul,Nat.mul_comm k 2,Nat.mul_comm l 2]
    ring
  have hProd : H^k*K^l*|f|^2 ≤ V^2*(|x|^k*|z|^l) := by
    rw [←hEq]
    exact hmul
  have hD : 0 < (3/4:ℝ)^(k+l) := by positivity
  have hD' : (3/4:ℝ)^(k+l)≤H^k*K^l := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hH _) (pow_le_pow_left₀ (by norm_num) hK _)
      (by positivity) (pow_nonneg (by linarith) _)
  have hfin := (mul_le_mul_of_nonneg_right hD' (sq_nonneg |f|)).trans hProd
  rw [mul_comm] at hfin
  have h := (le_div_iff₀ hD).2 hfin
  rw [div_eq_mul_inv,←inv_pow,show (3/4:ℝ)⁻¹=4/3 by norm_num] at h
  exact h.trans_eq (by ring)
end DotFaltArchRootMass
end
