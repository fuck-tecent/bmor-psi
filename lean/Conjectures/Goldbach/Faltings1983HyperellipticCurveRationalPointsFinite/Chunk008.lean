import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk007

-- FaltActualSectionPoleTop
section
open Polynomial
namespace DotFaltInfinityField
open DotFaltIncidence
variable {K : Type*} [Field K] [CharZero K]
theorem actual_section_pole_top_nonzero (g : ℕ) (c : K) (A B : K[X])
    (hab : A≠0 ∨ B≠0) :
    let S := A.support.disjSum B.support
    let a : ℕ ⊕ ℕ → K := Sum.elim A.coeff B.coeff
    let i : ℕ ⊕ ℕ → ℕ := Sum.elim id id
    let j : ℕ ⊕ ℕ → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
    chartOrigin (hyperW g c) (chartClearSection S g (sectionPoleWeight g A B) c a i j)≠0 := by
  classical
  intro S a i j
  let L := sectionPoleWeight g A B
  have hAdeg (n : ℕ) (h : Sum.inl n ∈ S) : n≤A.natDegree := by
    exact A.le_natDegree_of_mem_supp n (by simpa [S] using h)
  have hBdeg (n : ℕ) (h : Sum.inr n ∈ S) : n≤B.natDegree := by
    exact B.le_natDegree_of_mem_supp n (by simpa [S] using h)
  have hl (n : ℕ) : 2*i (Sum.inl n)+(2*g+1)*j (Sum.inl n)=2*n := by simp [i,j]
  have hr (n : ℕ) : 2*i (Sum.inr n)+(2*g+1)*j (Sum.inr n)=2*n+2*g+1 := by
    simp [i,j]; omega
  by_cases hB : B=0
  · have hA : A≠0 := hab.resolve_right (not_not_intro hB)
    have hL : L=2*A.natDegree := by simp [L,sectionPoleWeight,hB]
    let t : ℕ ⊕ ℕ := Sum.inl A.natDegree
    have ht : t∈S := by simp [S,t,mem_support_iff,coeff_natDegree,leadingCoeff_ne_zero.mpr hA]
    have hEq : 2*i t+(2*g+1)*j t=L := (hl _).trans hL.symm
    have hlt : ∀ s∈S, s≠t → 2*i s+(2*g+1)*j s<L := by
      intro s hs hn
      rcases s with n | n
      · rw [hl,hL]
        have hne : n≠A.natDegree := fun h => hn (congrArg Sum.inl h)
        have hle := hAdeg n hs
        omega
      · exfalso
        simpa [S,hB] using hs
    rw [chartOrigin_clearSection_top S g L c a i j t ht hEq hlt]
    exact leadingCoeff_ne_zero.mpr hA
  · by_cases haB : 2*B.natDegree+2*g+1≤2*A.natDegree
    · have haLt : 2*B.natDegree+2*g+1<2*A.natDegree := by omega
      have hA : A≠0 := by intro h; simp [h] at haB
      have hL : L=2*A.natDegree := by
        unfold L sectionPoleWeight
        rw [if_neg hB,max_eq_left (by omega)]
      let t : ℕ ⊕ ℕ := Sum.inl A.natDegree
      have ht : t∈S := by simp [S,t,mem_support_iff,coeff_natDegree,leadingCoeff_ne_zero.mpr hA]
      have hEq : 2*i t+(2*g+1)*j t=L := (hl _).trans hL.symm
      have hlt : ∀ s∈S, s≠t → 2*i s+(2*g+1)*j s<L := by
        intro s hs hn
        rcases s with n | n
        · rw [hl,hL]
          have hne : n≠A.natDegree := fun h => hn (congrArg Sum.inl h)
          have hle := hAdeg n hs
          omega
        · rw [hr,hL]
          have hle := hBdeg n hs
          omega
      rw [chartOrigin_clearSection_top S g L c a i j t ht hEq hlt]
      exact leadingCoeff_ne_zero.mpr hA
    · have hL : L=2*B.natDegree+2*g+1 := by
        unfold L sectionPoleWeight
        rw [if_neg hB,max_eq_right (by omega)]
        omega
      let t : ℕ ⊕ ℕ := Sum.inr B.natDegree
      have ht : t∈S := by simp [S,t,mem_support_iff,coeff_natDegree,leadingCoeff_ne_zero.mpr hB]
      have hEq : 2*i t+(2*g+1)*j t=L := (hr _).trans hL.symm
      have hlt : ∀ s∈S, s≠t → 2*i s+(2*g+1)*j s<L := by
        intro s hs hn
        rcases s with n | n
        · rw [hl,hL]
          have hle := hAdeg n hs
          omega
        · rw [hr,hL]
          have hne : n≠B.natDegree := fun h => hn (congrArg Sum.inr h)
          have hle := hBdeg n hs
          omega
      rw [chartOrigin_clearSection_top S g L c a i j t ht hEq hlt]
      exact leadingCoeff_ne_zero.mpr hB
end DotFaltInfinityField
end

-- FaltNormDegreeSectionPole
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [Field K]
theorem norm_degree_eq_section_pole (g : ℕ) (c : K) (A B : K[X]) :
    (A^2-B^2*(X^(2*g+1)+C c)).natDegree=sectionPoleWeight g A B := by
  classical
  by_cases hB : B=0
  · simp [hB,sectionPoleWeight,natDegree_pow,Nat.mul_comm]
  · let F : K[X] := X^(2*g+1)+C c
    let C₀ := B^2*F
    have hF : F.Monic := monic_X_pow_add_C _ (by omega)
    have hdeg : C₀.natDegree=2*B.natDegree+(2*g+1) := by
      dsimp [C₀]
      rw [natDegree_mul (pow_ne_zero 2 hB) hF.ne_zero,natDegree_pow,
        show F.natDegree=2*g+1 by unfold F; rw [natDegree_X_pow_add_C]]
    have hA : (A^2).natDegree=2*A.natDegree := by rw [natDegree_pow,Nat.mul_comm]
    change (A^2-C₀).natDegree=_
    rw [sectionPoleWeight,if_neg hB]
    by_cases hlt : (A^2).natDegree<C₀.natDegree
    · have hmax : 2*A.natDegree≤2*B.natDegree+(2*g+1) := by omega
      rw [max_eq_right hmax,←hdeg,←natDegree_neg (A^2-C₀),neg_sub]
      exact natDegree_sub_eq_left_of_natDegree_lt hlt
    · have hgt : C₀.natDegree<(A^2).natDegree := by omega
      have hmax : 2*B.natDegree+(2*g+1)≤2*A.natDegree := by omega
      rw [max_eq_left hmax,←hA]
      exact natDegree_sub_eq_left_of_natDegree_lt hgt
end DotFaltIncidence
end

-- FaltPrimitiveContentEvenCap
section
open Polynomial
namespace DotFaltReciprocity
open DotFaltIncidence
variable {K : Type*} [Field K]
set_option maxHeartbeats 1000000 in
theorem section_polynomials_bounded_by_even_cap (g k : ℕ) (c : K) (A B : K[X])
    (hwt : sectionPoleWeight g A B≤2*k) :
    A.natDegree≤k ∧ B.natDegree≤k-(g+1) ∧
      (A^2-B^2*(X^(2*g+1)+C c)).natDegree≤2*k := by
  classical
  have hdeg := (norm_degree_eq_section_pole g c A B).trans_le hwt
  unfold sectionPoleWeight at hwt
  have hA := (le_max_left _ _).trans hwt
  have hB := (le_max_right _ _).trans hwt
  refine ⟨by omega,?_,hdeg⟩
  by_cases h : B=0
  · simp [h]
  · rw [if_neg h] at hB
    omega
set_option maxHeartbeats 1000000 in
theorem primitive_content_even_cap
    (g k : ℕ) (c : K) (A B : K[X]) (hBn : B≠0)
    (hcap : sectionPoleWeight g A B≤2*k) :
    ∃ D A₀ B₀ : K[X], D≠0 ∧ B₀≠0 ∧ IsCoprime A₀ B₀ ∧
      A=D*A₀ ∧ B=D*B₀ ∧ D.natDegree+g+1≤k ∧
      A₀.natDegree≤k-D.natDegree ∧ B₀.natDegree≤k-D.natDegree-(g+1) ∧
      2*k-(A^2-B^2*(X^(2*g+1)+C c)).natDegree =
        2*(k-D.natDegree)-(A₀^2-B₀^2*(X^(2*g+1)+C c)).natDegree := by
  classical
  letI : GCDMonoid K[X] := EuclideanDomain.gcdMonoid _
  let D := GCDMonoid.gcd A B
  let A₀ := A/D
  let B₀ := B/D
  have hD : D≠0 := gcd_ne_zero_of_right hBn
  have ha : A=D*A₀ := (EuclideanDomain.mul_div_cancel' hD (GCDMonoid.gcd_dvd_left A B)).symm
  have hb : B=D*B₀ := (EuclideanDomain.mul_div_cancel' hD (GCDMonoid.gcd_dvd_right A B)).symm
  have hb₀ : B₀≠0 := fun hn => hBn (by rw [hb,hn,mul_zero])
  have hprim : IsCoprime A₀ B₀ := isCoprime_div_gcd_div_gcd hBn
  obtain ⟨hA,hB,hN⟩ := section_polynomials_bounded_by_even_cap g k c A B hcap
  have hdB := congrArg natDegree hb
  rw [natDegree_mul hD hb₀] at hdB
  have hsum : D.natDegree+g+1≤k := by
    have hh : 2*B.natDegree+(2*g+1)≤2*k := by
      unfold sectionPoleWeight at hcap
      have hbcap : (if B=0 then 0 else 2*B.natDegree+(2*g+1))≤2*k :=
        (le_max_right _ _).trans hcap
      rwa [if_neg hBn] at hbcap
    omega
  have h₀A : A₀.natDegree≤k-D.natDegree := by
    by_cases ha₀ : A₀=0
    · simp [ha₀]
    · have hh := congrArg natDegree ha
      rw [natDegree_mul hD ha₀] at hh
      omega
  have h₀B : B₀.natDegree≤k-D.natDegree-(g+1) := by omega
  have hfactor : A^2-B^2*(X^(2*g+1)+C c)=D^2*(A₀^2-B₀^2*(X^(2*g+1)+C c)) := by
    conv_lhs => rw [ha,hb]
    ring
  have hfin : 2*k-(A^2-B^2*(X^(2*g+1)+C c)).natDegree =
      2*(k-D.natDegree)-(A₀^2-B₀^2*(X^(2*g+1)+C c)).natDegree := by
    rw [hfactor,natDegree_mul (pow_ne_zero 2 hD) (affine_section_norm_ne_zero g c A₀ B₀ (Or.inr hb₀)),
      natDegree_pow]
    omega
  exact ⟨D,A₀,B₀,hD,hb₀,hprim,ha,hb,hsum,h₀A,h₀B,hfin⟩
end DotFaltReciprocity
end

-- FaltReducedBranchSplit
section
open Polynomial
open scoped nonZeroDivisors
namespace DotFaltMumford
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem reduced_branch_gcd_split (u v F : ℚ[X]) (hu : u.Monic)
    (hF : Squarefree F) (hdiv : u ∣ F-v^2) :
    ∃ w q : ℚ[X], w.Monic ∧ q.Monic ∧ u=w*q ∧ w∣F ∧ w∣v ∧
      IsCoprime q F ∧ IsCoprime w q ∧ q∣F-v^2 ∧ q.natDegree≤u.natDegree := by
  classical
  letI : GCDMonoid ℚ[X] := EuclideanDomain.gcdMonoid _
  let d := GCDMonoid.gcd u F
  have hdU : d∣u := GCDMonoid.gcd_dvd_left _ _
  have hdF : d∣F := GCDMonoid.gcd_dvd_right _ _
  have hd₀ : d≠0 := ne_zero_of_dvd_ne_zero hu.ne_zero hdU
  let w := normalize d
  have hw : w.Monic := Polynomial.monic_normalize hd₀
  have hwd : w∣d := normalize_dvd_iff.mpr dvd_rfl
  have hdw : d∣w := dvd_normalize_iff.mpr dvd_rfl
  have hwU := hwd.trans hdU
  have hwF := hwd.trans hdF
  obtain ⟨q,hU⟩ := hwU
  have hq : q.Monic := hw.of_mul_monic_left (hU ▸ hu)
  have hqU : q∣u := ⟨w,hU.trans (mul_comm _ _)⟩
  have hqF : IsCoprime q F := by
    apply isRelPrime_iff_isCoprime.mp
    intro x hxq hxF
    have hxU := hxq.trans hqU
    have hxw : x∣w := (GCDMonoid.dvd_gcd hxU hxF).trans hdw
    have hxV₂ : x∣v^2 := by
      have hh := dvd_sub hxF (hxU.trans hdiv)
      rwa [sub_sub_cancel] at hh
    have hxV := ((hF.squarefree_of_dvd hxF).dvd_pow_iff_dvd (by decide : (2:ℕ)≠0)).mp hxV₂
    by_contra hn
    apply branch_prime_sq_not_dvd_norm hF hn hxV
    have hh : x*x∣w*q := mul_dvd_mul hxw hxq
    rw [←hU,←pow_two] at hh
    exact hh.trans hdiv
  have hwV₂ : w∣v^2 := by
    have hh := dvd_sub hwF (hwd.trans hdU |>.trans hdiv)
    rwa [sub_sub_cancel] at hh
  have hwV := ((hF.squarefree_of_dvd hwF).dvd_pow_iff_dvd (by decide : (2:ℕ)≠0)).mp hwV₂
  refine ⟨w,q,hw,hq,hU,hwF,hwV,hqF,(hqF.of_isCoprime_of_dvd_right hwF).symm,
    hqU.trans hdiv,natDegree_le_of_dvd hqU hu.ne_zero⟩
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_reduced_branch_split (hc : c≠0) (u v : ℚ[X]) (hu : u.Monic)
    (hdiv : u∣(((X:ℚ[X])^(2*g+1)+C c))-v^2) :
    ∃ w q : ℚ[X], w.Monic ∧ q.Monic ∧ u=w*q ∧ w∣(((X:ℚ[X])^(2*g+1)+C c)) ∧ IsCoprime q (((X:ℚ[X])^(2*g+1)+C c)) ∧
      q∣(((X:ℚ[X])^(2*g+1)+C c))-v^2 ∧ q.natDegree≤u.natDegree ∧
      primitiveAffineIdeal g c u v=primitiveAffineIdeal g c w 0*primitiveAffineIdeal g c q v ∧
      (ClassGroup.mk0 (primitiveAffineIdealUnit g c hc w 0))^2=1 ∧
      ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u v)=
        ClassGroup.mk0 (primitiveAffineIdealUnit g c hc w 0)*
          ClassGroup.mk0 (primitiveAffineIdealUnit g c hc q v) := by
  have hFs : Squarefree (((X:ℚ[X])^(2*g+1)+C c)) := DotFaltPolynomial.affine_squarefree _ c (by omega) hc
  obtain ⟨w,q,hw,hq,he,hwF,hwV,hqF,hcop,hqd,hdeg⟩ := reduced_branch_gcd_split u v (((X:ℚ[X])^(2*g+1)+C c)) hu hFs hdiv
  have hI : primitiveAffineIdeal g c w 0*primitiveAffineIdeal g c q v=primitiveAffineIdeal g c u v := by
    rw [he]
    exact primitiveAffineIdeal_CRT_mul g c w q 0 v v hcop (by simpa using hwV) (by simp)
  have hT := primitiveAffineClass_branch_sq g c hc w 0 hw.ne_zero hwF (dvd_zero _)
  have hT' : (ClassGroup.mk0 (primitiveAffineIdealUnit g c hc w 0))^2=1 := by
    change (ClassGroup.mk0 (primitiveAffineIdealNZ g c hc w 0 hw.ne_zero))^2=1 at hT
    exact hT
  refine ⟨w,q,hw,hq,he,hwF,hqF,hqd,hdeg,hI.symm,hT',?_⟩
  rw [← map_mul]
  exact congrArg ClassGroup.mk0 (Subtype.ext hI.symm)
end
end DotFaltMumford
end

-- FaltTrimProductNorm
section
namespace DotFaltProductNorm
open Polynomial
theorem not_isSquare_of_intDegree {K : Type*} [Field K] (f : RatFunc K)
    (hodd : Odd f.intDegree) : ¬ IsSquare f := by
  rintro ⟨r,hr⟩
  have h0 : r ≠ 0 := by
    intro h
    rw [h, mul_zero] at hr
    rw [hr, RatFunc.intDegree_zero] at hodd
    exact (by decide : ¬ Odd (0:ℤ)) hodd
  rw [hr, RatFunc.intDegree_mul h0 h0] at hodd
  obtain ⟨k,hk⟩ := hodd
  omega
theorem not_isSquare_C {K : Type*} [Field K] {f : K}
    (hf : ¬ IsSquare f) : ¬ IsSquare (RatFunc.C f) := by
  rintro ⟨r,hr⟩
  have he := RatFunc.num_denom_mul r r
  rw [← hr, RatFunc.num_C, RatFunc.denom_C, mul_one] at he
  apply hf
  refine ⟨r.num.leadingCoeff, ?_⟩
  simpa only [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    (RatFunc.monic_denom r).leadingCoeff, mul_one] using congrArg Polynomial.leadingCoeff he
theorem not_isSquare_quadratic_map {K : Type*} [Field K] [CharZero K] {f h : K}
    (hf0 : f ≠ 0) (hh : ¬ IsSquare h) (hhf : ¬ IsSquare (h/f)) :
    ¬ IsSquare (algebraMap K (QuadraticAlgebra K f 0) h) := by
  rintro ⟨r,hr⟩
  have hm := congrArg QuadraticAlgebra.im hr
  have hre := congrArg QuadraticAlgebra.re hr
  simp at hm hre
  have hm' : (2:K)*(r.re*r.im)=0 := by linear_combination -hm
  have hz : r.re*r.im=0 := (mul_eq_zero.mp hm').resolve_left (by norm_num)
  rcases mul_eq_zero.mp hz with hz | hz
  · apply hhf
    refine ⟨r.im, ?_⟩
    apply (div_eq_iff hf0).mpr
    simp [hz] at hre
    linear_combination hre
  · apply hh
    refine ⟨r.re, ?_⟩
    simpa [hz] using hre
theorem nested_norm_formula {K : Type*} [Field K] (f h A B C E : K) :
    let L := QuadraticAlgebra K f 0
    let T := QuadraticAlgebra L (algebraMap K L h) 0
    let z : T := ⟨(⟨A,B⟩ : L), (⟨C,E⟩ : L)⟩
    QuadraticAlgebra.norm (QuadraticAlgebra.norm z) =
      (A^2+B^2*f-h*(C^2+E^2*f))^2-4*f*(A*B-h*C*E)^2 := by
  simp [QuadraticAlgebra.norm_def, pow_two]
  ring
private theorem alg_norm_eq_quad {R : Type*} [CommRing R] {f h : R}
    (z : QuadraticAlgebra R f h) :
    Algebra.norm R z = QuadraticAlgebra.norm z := by
  have hm : Algebra.leftMulMatrix (QuadraticAlgebra.basis f h) z =
      !![z.re, f*z.im; z.im, z.re+h*z.im] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.leftMulMatrix_eq_repr_mul]
  rw [Algebra.norm_eq_matrix_det (QuadraticAlgebra.basis f h), hm,
    Matrix.det_fin_two_of, QuadraticAlgebra.norm_def]
  ring
theorem algebra_norm_formula {K : Type*} [Field K] (f h A B C E : K) :
    let L := QuadraticAlgebra K f 0
    let T := QuadraticAlgebra L (algebraMap K L h) 0
    let z : T := ⟨(⟨A,B⟩ : L), (⟨C,E⟩ : L)⟩
    Algebra.norm K z =
      (A^2+B^2*f-h*(C^2+E^2*f))^2-4*f*(A*B-h*C*E)^2 := by
  dsimp only
  rw [← Algebra.norm_norm (S := QuadraticAlgebra K f 0),
    alg_norm_eq_quad, alg_norm_eq_quad]
  exact nested_norm_formula f h A B C E
theorem nested_norm_nonzero {K : Type*} [Field K] [CharZero K]
    {f h A B C E : K} (hf : ¬ IsSquare f) (hh : ¬ IsSquare h)
    (hhf : ¬ IsSquare (h/f)) (hz : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ E ≠ 0) :
      (A^2+B^2*f-h*(C^2+E^2*f))^2-4*f*(A*B-h*C*E)^2 ≠ 0 := by
  have hf0 : f ≠ 0 := fun h0 => hf (h0.symm ▸ IsSquare.zero)
  let L := QuadraticAlgebra K f 0
  let h' := algebraMap K L h
  let T := QuadraticAlgebra L h' 0
  let z : T := ⟨(⟨A,B⟩ : L), (⟨C,E⟩ : L)⟩
  letI : Fact (¬ IsSquare f) := ⟨hf⟩
  letI : Fact (¬ IsSquare h') := ⟨not_isSquare_quadratic_map hf0 hh hhf⟩
  have hz' : z ≠ 0 := by
    intro hz0
    have hA := congrArg (fun z : T => z.re.re) hz0
    have hB := congrArg (fun z : T => z.re.im) hz0
    have hC := congrArg (fun z : T => z.im.re) hz0
    have hE := congrArg (fun z : T => z.im.im) hz0
    exact hz.elim (fun h => h hA) (fun H => H.elim (fun h => h hB)
      (fun H => H.elim (fun h => h hC) (fun h => h hE)))
  rw [← nested_norm_formula f h A B C E]
  exact fun H => hz' (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp
    (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp H))
theorem independent_coordinate_radicands {K : Type*} [Field K]
    (f : RatFunc K) (h : RatFunc (RatFunc K)) (hf : Odd f.intDegree) (hh : Odd h.intDegree) :
    ¬ IsSquare (RatFunc.C f) ∧ ¬ IsSquare h ∧ ¬ IsSquare (h / RatFunc.C f) := by
  have hfn := not_isSquare_of_intDegree f hf
  have hhn := not_isSquare_of_intDegree h hh
  have hfc := not_isSquare_C hfn
  have hn0 : h ≠ 0 := fun h0 => hhn (h0.symm ▸ IsSquare.zero)
  have hfc0 : RatFunc.C f ≠ 0 := fun h0 => hfc (h0.symm ▸ IsSquare.zero)
  refine ⟨hfc,hhn,not_isSquare_of_intDegree _ ?_⟩
  simpa [RatFunc.intDegree_div hn0 hfc0] using hh
theorem odd_coordinate_degree {F : Type*} [Field F] (g : ℕ) (c : F) :
    Odd ((RatFunc.X^(2*g+1)+RatFunc.C c : RatFunc F).intDegree) := by
  have hz : (RatFunc.X^(2*g+1)+RatFunc.C c : RatFunc F) =
      algebraMap (Polynomial F) (RatFunc F) (Polynomial.X^(2*g+1)+Polynomial.C c) := by
    simp only [map_add, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [hz,RatFunc.intDegree_polynomial,Polynomial.natDegree_X_pow_add_C]
  exact ⟨(g:ℤ), by push_cast; ring⟩
theorem hyperelliptic_radicands {K : Type*} [Field K] (g : ℕ) (c : K) :
    let fx : RatFunc K := RatFunc.X^(2*g+1)+RatFunc.C c
    let fy : RatFunc (RatFunc K) := RatFunc.X^(2*g+1)+RatFunc.C (RatFunc.C c)
    ¬ IsSquare (RatFunc.C fx) ∧ ¬ IsSquare fy ∧ ¬ IsSquare (fy/RatFunc.C fx) := by
  exact independent_coordinate_radicands
    (RatFunc.X^(2*g+1)+RatFunc.C c)
    (RatFunc.X^(2*g+1)+RatFunc.C (RatFunc.C c))
    (odd_coordinate_degree g c) (odd_coordinate_degree g (RatFunc.C c))
theorem hyperelliptic_product_norm_nonzero {K : Type*} [Field K] [CharZero K]
    (g : ℕ) (c : K) (A B C E : RatFunc (RatFunc K))
    (hz : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ E ≠ 0) :
    let f : RatFunc (RatFunc K) := RatFunc.C (RatFunc.X^(2*g+1)+RatFunc.C c)
    let h : RatFunc (RatFunc K) := RatFunc.X^(2*g+1)+RatFunc.C (RatFunc.C c)
    (A^2+B^2*f-h*(C^2+E^2*f))^2-4*f*(A*B-h*C*E)^2 ≠ 0 := by
  obtain ⟨hf, hh, hhf⟩ := hyperelliptic_radicands g c
  exact nested_norm_nonzero hf hh hhf hz
end DotFaltProductNorm
end

-- FaltAffineNormGap
section
open Polynomial
noncomputable section
namespace DotFaltAffineNormGap
variable {K : Type*} [Field K]
theorem norm_eq_explicit (f : K[X]) (z : QuadraticAlgebra K[X] f 0) :
    Algebra.norm K[X] z = z.re^2 - f*z.im^2 := by
  have hm : Algebra.leftMulMatrix (QuadraticAlgebra.basis f 0) z =
      !![z.re, f*z.im; z.im, z.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.leftMulMatrix_eq_repr_mul]
  rw [Algebra.norm_eq_matrix_det (QuadraticAlgebra.basis f 0), hm, Matrix.det_fin_two_of]
  ring
theorem norm_degree_lb (d : ℕ) (hd : 0 < d) (hodd : Odd d) (c : K)
    (z : QuadraticAlgebra K[X] (X^d + C c) 0) (hz : z.im ≠ 0) :
    d ≤ (Algebra.norm K[X] z).natDegree := by
  rw [norm_eq_explicit]
  have hf : (X^d + C c : K[X]) ≠ 0 := by
    intro h
    have hD := congrArg natDegree h
    rw [natDegree_X_pow_add_C, natDegree_zero] at hD
    omega
  have hp : (z.re^2).natDegree = 2*z.re.natDegree := natDegree_pow _ _
  have hq : ((X^d + C c)*z.im^2).natDegree = d+2*z.im.natDegree := by
    rw [natDegree_mul hf (pow_ne_zero _ hz), natDegree_X_pow_add_C, natDegree_pow]
  obtain ⟨k,hk⟩ := hodd
  have hne : (z.re^2).natDegree ≠ ((X^d + C c)*z.im^2).natDegree := by
    rw [hp,hq]
    omega
  rcases lt_or_gt_of_ne hne with hl | hr
  · rw [natDegree_sub_eq_right_of_natDegree_lt hl,hq]
    omega
  · rw [natDegree_sub_eq_left_of_natDegree_lt hr]
    rw [hq] at hr
    omega
theorem no_y_coefficient_of_small_colength (d : ℕ) (hd : 0 < d) (hodd : Odd d) (c : K)
    [IsDomain (QuadraticAlgebra K[X] (X^d + C c) 0)]
    (z : QuadraticAlgebra K[X] (X^d + C c) 0) (hz : z ≠ 0)
    (hsmall : Module.finrank K (QuadraticAlgebra K[X] (X^d + C c) 0 ⧸
      Ideal.span {z}) < d) : z.im = 0 := by
  by_contra hi
  have hc := finrank_quotient_span_eq_natDegree_norm
    (QuadraticAlgebra.basis (X^d + C c) 0) hz
  have hl := norm_degree_lb d hd hodd c z hi
  exact (not_lt_of_ge (hc.symm ▸ hl)) hsmall
end DotFaltAffineNormGap
end
end

-- FaltPrimitiveFrameDeterminant
section
open Polynomial
namespace DotFaltMumford
theorem associated_of_two_sided_column_span {R : Type*} [CommRing R]
    {a b c d p q r s : R}
    (h₁ : ∃ x y : R, a = p*x + q*y ∧ c = r*x + s*y)
    (h₂ : ∃ x y : R, b = p*x + q*y ∧ d = r*x + s*y)
    (h₃ : ∃ x y : R, p = a*x + b*y ∧ r = c*x + d*y)
    (h₄ : ∃ x y : R, q = a*x + b*y ∧ s = c*x + d*y) :
    (a*d-b*c ∣ p*s-q*r) ∧ (p*s-q*r ∣ a*d-b*c) := by
  obtain ⟨x,y,hx,hy⟩ := h₁
  obtain ⟨z,w,hz,hw⟩ := h₂
  obtain ⟨x',y',hx',hy'⟩ := h₃
  obtain ⟨z',w',hz',hw'⟩ := h₄
  constructor
  · refine ⟨x'*w'-z'*y',?_⟩
    rw [hx',hy',hz',hw']
    ring
  · refine ⟨x*w-z*y,?_⟩
    rw [hx,hy,hz,hw]
    ring
theorem scaled_primitive_frame_determinants_dvd_dvd {K : Type*} [Field K]
    (f : K[X]) (z : QuadraticAlgebra K[X] f 0) (w u₁ u₂ v₁ v₂ : K[X])
    (hframe : ∀ a b : K[X],
      (∃ x y : K[X], a = w*(u₁*x+v₁*y) ∧ b = w*y) ↔
      (∃ x y : K[X], a = (z.re*u₂)*x + (z.re*v₂+f*z.im)*y ∧
                     b = (z.im*u₂)*x + (z.im*v₂+z.re)*y)) :
    (w^2*u₁ ∣ Algebra.norm K[X] z*u₂) ∧ (Algebra.norm K[X] z*u₂ ∣ w^2*u₁) := by
  let a := w*u₁
  let b := w*v₁
  let p := z.re*u₂
  let q := z.re*v₂+f*z.im
  let r := z.im*u₂
  let s := z.im*v₂+z.re
  have heq (α β : K[X]) :
      (∃ x y : K[X], α = a*x+b*y ∧ β = 0*x+w*y) ↔
      (∃ x y : K[X], α = p*x+q*y ∧ β = r*x+s*y) := by
    have hh := hframe α β
    have h (x y : K[X]) : a*x+b*y = w*(u₁*x+v₁*y) := by dsimp [a,b]; ring
    simpa only [h,zero_mul,zero_add,p,q,r,s] using hh
  have h₁ := (heq a 0).mp ⟨1,0,by ring,by ring⟩
  have h₂ := (heq b w).mp ⟨0,1,by ring,by ring⟩
  have h₃ := (heq p r).mpr ⟨1,0,by ring,by ring⟩
  have h₄ := (heq q s).mpr ⟨0,1,by ring,by ring⟩
  obtain ⟨hL,hR⟩ := associated_of_two_sided_column_span h₁ h₂ h₃ h₄
  have hdetL : a*w-b*0 = w^2*u₁ := by dsimp [a,b]; ring
  have hdetR : p*s-q*r = Algebra.norm K[X] z*u₂ := by
    rw [DotFaltAffineNormGap.norm_eq_explicit]
    dsimp [p,q,r,s]
    ring
  rw [hdetL,hdetR] at hL hR
  exact ⟨hL,hR⟩
theorem norm_degree_of_scaled_primitive_frames {K : Type*} [Field K]
    (f : K[X]) (z : QuadraticAlgebra K[X] f 0) (w u₁ u₂ v₁ v₂ : K[X])
    (hw : w ≠ 0) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hframe : ∀ a b : K[X],
      (∃ x y : K[X], a = w*(u₁*x+v₁*y) ∧ b = w*y) ↔
      (∃ x y : K[X], a = (z.re*u₂)*x + (z.re*v₂+f*z.im)*y ∧
                     b = (z.im*u₂)*x + (z.im*v₂+z.re)*y)) :
    (Algebra.norm K[X] z).natDegree + u₂.natDegree =
      2*w.natDegree + u₁.natDegree := by
  obtain ⟨hL,hR⟩ := scaled_primitive_frame_determinants_dvd_dvd f z w u₁ u₂ v₁ v₂ hframe
  have hleft : w^2*u₁ ≠ 0 := mul_ne_zero (pow_ne_zero _ hw) hu₁
  have hright : Algebra.norm K[X] z*u₂ ≠ 0 := fun h =>
    hleft (zero_dvd_iff.mp (h ▸ hR))
  have hNorm : Algebra.norm K[X] z ≠ 0 := fun h => hright (by rw [h,zero_mul])
  have hdegree := le_antisymm (natDegree_le_of_dvd hR hleft) (natDegree_le_of_dvd hL hright)
  rw [natDegree_mul hNorm hu₂, natDegree_mul (pow_ne_zero _ hw) hu₁, natDegree_pow] at hdegree
  exact hdegree
end DotFaltMumford
end

-- FaltQuadPrimitiveFrame
section
namespace DotFaltMumford
variable {R : Type*} [CommRing R]
open scoped Classical in
theorem quad_primitive_ideal_frame (f u v a b : R) (h : u ∣ f-v^2) :
    (⟨a,b⟩ : Quad f) ∈ Ideal.span {(⟨u,0⟩ : Quad f), (⟨v,1⟩ : Quad f)} ↔
      ∃ r s : R, a = u*r+v*s ∧ b=s := by
  obtain ⟨k,hk⟩ := h
  constructor
  · intro hm
    obtain ⟨z,w,hw⟩ := Ideal.mem_span_pair.mp hm
    have ha := congrArg QuadraticAlgebra.re hw
    have hb := congrArg QuadraticAlgebra.im hw
    simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,mul_zero,
      zero_add,add_zero,mul_one] at ha hb
    refine ⟨z.re+w.im*k-v*z.im,b,?_,rfl⟩
    rw [← ha,← hb]
    linear_combination w.im * hk
  · rintro ⟨r,s,rfl,rfl⟩
    refine Ideal.mem_span_pair.mpr ⟨(⟨r,0⟩ : Quad f),(⟨b,0⟩ : Quad f),?_⟩
    ext <;> simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,mul_zero,
      zero_add,add_zero,mul_one] <;> ring
end DotFaltMumford
end

-- FaltActualPrimitiveFrame
section
open Polynomial
namespace DotFaltMumford
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
theorem actual_primitive_ideal_frame (hc : c ≠ 0) (u v a b : ℚ[X])
    (hd : u ∣ (X^(2*g+1)+C c)-v^2) :
    (algebraMap ℚ[X] (CurveAffineIntegers g c) a +
      algebraMap ℚ[X] (CurveAffineIntegers g c) b * DotFaltAffineIntegral.yA (2*g+1) c)
      ∈ primitiveAffineIdeal g c u v ↔
      ∃ r s : ℚ[X], a = u*r+v*s ∧ b=s := by
  let e := quadraticAffineIntegralEquiv g c hc
  let U : CurveReducedPairs g c := ⟨u,0⟩
  let V : CurveReducedPairs g c := ⟨v,1⟩
  let z : CurveReducedPairs g c := ⟨a,b⟩
  let J : Ideal (CurveReducedPairs g c) := Ideal.span {U,V}
  have hU : e U = algebraMap ℚ[X] (CurveAffineIntegers g c) u := by
    simpa only [map_zero,zero_mul,add_zero] using quadraticAffineIntegralEquiv_pair g c hc u 0
  have hV : e V = algebraMap ℚ[X] (CurveAffineIntegers g c) v +
      DotFaltAffineIntegral.yA (2*g+1) c := by
    simpa only [map_one,one_mul] using quadraticAffineIntegralEquiv_pair g c hc v 1
  have hJ : J.map e.toRingHom = primitiveAffineIdeal g c u v := by
    change Ideal.map e.toRingHom (Ideal.span {U,V}) = _
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    change Ideal.span {e U,e V} = _
    exact congrArg₂ (fun x y => Ideal.span ({x,y} : Set (CurveAffineIntegers g c))) hU hV
  rw [← quadraticAffineIntegralEquiv_pair g c hc a b, ← hJ]
  change e.toRingHom z ∈ J.map e.toRingHom ↔ _
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  refine Iff.trans ?_ (quad_primitive_ideal_frame (X^(2*g+1)+C c) u v a b hd)
  constructor
  · rintro ⟨t,ht,he⟩
    change z ∈ J
    have hz : t = z := e.injective he
    exact hz ▸ ht
  · intro hz
    exact ⟨z,hz,rfl⟩
end
end DotFaltMumford
end

-- FaltActualScaledPrimitiveNorm
section
open Polynomial
namespace DotFaltMumford
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
theorem actual_scaled_primitive_frame (hc : c ≠ 0) (u v : ℚ[X])
    (hd : u ∣ (((X : ℚ[X])^(2*g+1)+C c))-v^2) (z : CurveReducedPairs g c) (a b : ℚ[X]) :
    quadraticAffineIntegralEquiv g c hc (⟨a,b⟩ : CurveReducedPairs g c) ∈
      Ideal.span {quadraticAffineIntegralEquiv g c hc z}*primitiveAffineIdeal g c u v ↔
    ∃ r s : ℚ[X], a = (z.re*u)*r+(z.re*v+(((X : ℚ[X])^(2*g+1)+C c))*z.im)*s ∧
                   b = (z.im*u)*r+(z.im*v+z.re)*s := by
  let e := quadraticAffineIntegralEquiv g c hc
  have hmem (x y : ℚ[X]) :
      e (⟨x,y⟩ : CurveReducedPairs g c) ∈ primitiveAffineIdeal g c u v ↔
      ∃ r s : ℚ[X], x=u*r+v*s ∧ y=s := by
    rw [quadraticAffineIntegralEquiv_pair]
    exact actual_primitive_ideal_frame g c hc u v x y hd
  have hm (r s : ℚ[X]) :
      z * (⟨u*r+v*s,s⟩ : CurveReducedPairs g c) =
        ⟨(z.re*u)*r+(z.re*v+(((X : ℚ[X])^(2*g+1)+C c))*z.im)*s,(z.im*u)*r+(z.im*v+z.re)*s⟩ := by
    rw [QuadraticAlgebra.ext_iff]
    constructor <;> simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      zero_mul,mul_zero,zero_add,add_zero] <;> ring
  rw [Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨x,hx⟩ := e.surjective p
    rw [← hx] at hp he
    obtain ⟨r,s,ha,hb⟩ := (hmem x.re x.im).mp hp
    have hcoord : x = (⟨u*r+v*s,s⟩ : CurveReducedPairs g c) :=
      QuadraticAlgebra.ext_iff.mpr ⟨ha,hb⟩
    change e z*e x=e ⟨a,b⟩ at he
    rw [← map_mul,hcoord,hm] at he
    have hpair := e.injective he
    exact ⟨r,s,(congrArg QuadraticAlgebra.re hpair).symm,(congrArg QuadraticAlgebra.im hpair).symm⟩
  · rintro ⟨r,s,rfl,rfl⟩
    refine ⟨e (⟨u*r+v*s,s⟩ : CurveReducedPairs g c),(hmem _ _).mpr ⟨r,s,rfl,rfl⟩,?_⟩
    change e z*e (⟨u*r+v*s,s⟩ : CurveReducedPairs g c) = _
    rw [← map_mul,hm]
theorem actual_scaled_primitive_norm_dvd_dvd (hc : c ≠ 0) (u₁ u₂ v₁ v₂ w : ℚ[X])
    (hd₁ : u₁ ∣ (((X : ℚ[X])^(2*g+1)+C c))-v₁^2) (hd₂ : u₂ ∣ (((X : ℚ[X])^(2*g+1)+C c))-v₂^2)
    (z : CurveReducedPairs g c)
    (he : Ideal.span {algebraMap ℚ[X] (CurveAffineIntegers g c) w}*primitiveAffineIdeal g c u₁ v₁ =
      Ideal.span {quadraticAffineIntegralEquiv g c hc z}*primitiveAffineIdeal g c u₂ v₂) :
    (w^2*u₁ ∣ Algebra.norm ℚ[X] z*u₂) ∧ (Algebra.norm ℚ[X] z*u₂ ∣ w^2*u₁) := by
  apply scaled_primitive_frame_determinants_dvd_dvd (((X : ℚ[X])^(2*g+1)+C c)) z w u₁ u₂ v₁ v₂
  intro a b
  let e := quadraticAffineIntegralEquiv g c hc
  have hm : e (⟨w,0⟩ : CurveReducedPairs g c) =
      algebraMap ℚ[X] (CurveAffineIntegers g c) w := by
    simpa only [map_zero,zero_mul,add_zero] using quadraticAffineIntegralEquiv_pair g c hc w 0
  have hL := actual_scaled_primitive_frame g c hc u₁ v₁ hd₁ (⟨w,0⟩ : CurveReducedPairs g c) a b
  rw [hm] at hL
  have hR := actual_scaled_primitive_frame g c hc u₂ v₂ hd₂ z a b
  have hring (r s : ℚ[X]) : w*(u₁*r+v₁*s)=w*u₁*r+w*v₁*s := by ring
  dsimp only at hL
  simp only [mul_zero,zero_mul,zero_add,add_zero,← hring] at hL
  rw [← he] at hR
  exact hL.symm.trans hR
theorem actual_scaled_primitive_norm_degree (hc : c ≠ 0) (u₁ u₂ v₁ v₂ w : ℚ[X])
    (hw : w ≠ 0) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hd₁ : u₁ ∣ (((X : ℚ[X])^(2*g+1)+C c))-v₁^2) (hd₂ : u₂ ∣ (((X : ℚ[X])^(2*g+1)+C c))-v₂^2)
    (z : CurveReducedPairs g c)
    (he : Ideal.span {algebraMap ℚ[X] (CurveAffineIntegers g c) w}*primitiveAffineIdeal g c u₁ v₁ =
      Ideal.span {quadraticAffineIntegralEquiv g c hc z}*primitiveAffineIdeal g c u₂ v₂) :
    (Algebra.norm ℚ[X] z).natDegree + u₂.natDegree =
      2*w.natDegree + u₁.natDegree := by
  obtain ⟨hL,hR⟩ := actual_scaled_primitive_norm_dvd_dvd g c hc u₁ u₂ v₁ v₂ w hd₁ hd₂ z he
  have hleft : w^2*u₁ ≠ 0 := mul_ne_zero (pow_ne_zero _ hw) hu₁
  have hright : Algebra.norm ℚ[X] z*u₂ ≠ 0 := fun h => hleft (zero_dvd_iff.mp (h ▸ hR))
  have hn : Algebra.norm ℚ[X] z ≠ 0 := fun h => hright (by rw [h,zero_mul])
  have hd := le_antisymm (natDegree_le_of_dvd hR hleft) (natDegree_le_of_dvd hL hright)
  rwa [natDegree_mul hn hu₂,natDegree_mul (pow_ne_zero _ hw) hu₁,natDegree_pow] at hd
end
end DotFaltMumford
end

-- FaltReducedIdealClassInjective
section
open Polynomial
open scoped nonZeroDivisors
namespace DotFaltMumford
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
theorem reduced_ideal_eq_of_class_eq (hc : c ≠ 0) (u₁ u₂ v₁ v₂ : ℚ[X])
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hd₁ : u₁ ∣ (((X : ℚ[X])^(2*g+1)+C c))-v₁^2) (hd₂ : u₂ ∣ (((X : ℚ[X])^(2*g+1)+C c))-v₂^2)
    (hf : Squarefree (((X : ℚ[X])^(2*g+1)+C c))) (hsmall : u₁.natDegree+u₂.natDegree < 2*g+1)
    (h : ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u₁ v₁) =
      ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u₂ v₂)) :
    primitiveAffineIdeal g c u₁ v₁ = primitiveAffineIdeal g c u₂ v₂ := by
  let i := algebraMap ℚ[X] (CurveAffineIntegers g c)
  let e := quadraticAffineIntegralEquiv g c hc
  let J₁ := primitiveAffineIdeal g c u₁ v₁
  let J₂ := primitiveAffineIdeal g c u₂ v₂
  let J' := primitiveAffineIdeal g c u₂ (-v₂)
  have hscalar (a : ℚ[X]) : e (⟨a,0⟩ : CurveReducedPairs g c) = i a := by
    simpa only [map_zero,zero_mul,add_zero] using quadraticAffineIntegralEquiv_pair g c hc a 0
  have hi (a : ℚ[X]) (ha : a ≠ 0) : i a ≠ 0 := by
    intro H
    have hzero : e (⟨a,0⟩ : CurveReducedPairs g c) = e 0 :=
      (hscalar a).trans (H.trans (map_zero e).symm)
    exact ha (congrArg QuadraticAlgebra.re (e.injective hzero))
  have hQ := hd₂
  obtain ⟨q,hq⟩ := hQ
  have ho : J₂*J'=Ideal.span {i u₂} := primitiveAffineIdeal_opposite_mul g c u₂ v₂ q hf hq
  have hInv : ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u₂ v₂) =
      (ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u₂ (-v₂)))⁻¹ :=
    ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨i u₂,hi u₂ hu₂,ho⟩
  obtain ⟨z,hz,hzI⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp (h.trans hInv)
  have hmul : J₁*J'=Ideal.span {z} := hzI
  have hpair : Ideal.span {i u₂}*J₁=Ideal.span {z}*J₂ := by
    rw [← ho,← hmul]
    ac_rfl
  let p := e.symm z
  have hp : e p = z := e.apply_symm_apply z
  have hnorm := actual_scaled_primitive_norm_degree g c hc u₁ u₂ v₁ v₂ u₂ hu₂ hu₁ hu₂
    hd₁ hd₂ p (by rw [hp]; exact hpair)
  have him : p.im=0 := by
    by_contra H
    have hbig := DotFaltAffineNormGap.norm_degree_lb (2*g+1) (by omega)
      (Fact.out : Odd (2*g+1)) c p H
    omega
  let k := p.re
  have hkPair : (⟨k,0⟩ : CurveReducedPairs g c)=p := by
    exact QuadraticAlgebra.ext_iff.mpr ⟨rfl,him.symm⟩
  have hzK : i k = z := (hscalar k).symm.trans ((congrArg e hkPair).trans hp)
  rw [← hzK] at hpair
  have hdiv : k ∣ u₂ ∧ u₂ ∣ k := by
    have f₁ := actual_scaled_primitive_frame g c hc u₁ v₁ hd₁ (⟨u₂,0⟩ : CurveReducedPairs g c)
      (u₂*v₁) u₂
    have f₂ := actual_scaled_primitive_frame g c hc u₂ v₂ hd₂ (⟨k,0⟩ : CurveReducedPairs g c)
      (u₂*v₁) u₂
    rw [hscalar] at f₁ f₂
    have hleft := f₁.mpr ⟨0,1,by simp,by simp⟩
    obtain ⟨_,s,_,hs⟩ := f₂.mp (hpair ▸ hleft)
    have f₃ := actual_scaled_primitive_frame g c hc u₂ v₂ hd₂ (⟨k,0⟩ : CurveReducedPairs g c)
      (k*v₂) k
    have f₄ := actual_scaled_primitive_frame g c hc u₁ v₁ hd₁ (⟨u₂,0⟩ : CurveReducedPairs g c)
      (k*v₂) k
    rw [hscalar] at f₃ f₄
    have hright := f₃.mpr ⟨0,1,by simp,by simp⟩
    obtain ⟨_,t,_,ht⟩ := f₄.mp (hpair.symm ▸ hright)
    exact ⟨⟨s,by simpa using hs⟩,⟨t,by simpa using ht⟩⟩
  have hsp : (Ideal.span {i k} : Ideal (CurveAffineIntegers g c)) = Ideal.span {i u₂} := by
    apply le_antisymm <;> rw [Ideal.span_singleton_le_span_singleton]
    · exact map_dvd i hdiv.2
    · exact map_dvd i hdiv.1
  rw [hsp] at hpair
  have hsp0 : (Ideal.span {i u₂} : Ideal (CurveAffineIntegers g c)) ≠ 0 := by
    intro H
    apply hi u₂ hu₂
    exact Ideal.span_singleton_eq_bot.mp (H.trans Ideal.zero_eq_bot)
  exact mul_left_cancel₀ hsp0 hpair
end
end DotFaltMumford
end

-- FaltActualPrimitiveUnique
section
open Polynomial
namespace DotFaltMumford
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) (hc : c ≠ 0)
include hc
theorem actual_primitive_contraction (u v a : ℚ[X])
    (hd : u ∣ (X^(2*g+1)+C c)-v^2) :
    algebraMap ℚ[X] (CurveAffineIntegers g c) a ∈ primitiveAffineIdeal g c u v ↔ u ∣ a := by
  have h := actual_primitive_ideal_frame g c hc u v a 0 hd
  rw [map_zero,zero_mul,add_zero] at h
  refine h.trans ?_
  constructor
  · rintro ⟨r,s,hr,hs⟩
    have hs' : s = 0 := hs.symm
    exact ⟨r, by simpa only [hs',mul_zero,add_zero] using hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨r,0,by simpa only [mul_zero,add_zero] using hr,rfl⟩
theorem actual_primitive_support_unique (u₁ v₁ u₂ v₂ : ℚ[X])
    (hm₁ : u₁.Monic) (hm₂ : u₂.Monic)
    (h₁ : u₁ ∣ (X^(2*g+1)+C c)-v₁^2) (h₂ : u₂ ∣ (X^(2*g+1)+C c)-v₂^2)
    (he : primitiveAffineIdeal g c u₁ v₁ = primitiveAffineIdeal g c u₂ v₂) :
    u₁ = u₂ := by
  have hx₁ := (actual_primitive_contraction g c hc u₁ v₁ u₁ h₁).mpr (dvd_refl u₁)
  have hx₂ := (actual_primitive_contraction g c hc u₂ v₂ u₂ h₂).mpr (dvd_refl u₂)
  rw [he] at hx₁
  rw [← he] at hx₂
  exact eq_of_monic_of_associated hm₁ hm₂
    (associated_of_dvd_dvd ((actual_primitive_contraction g c hc u₁ v₁ u₂ h₁).mp hx₂)
      ((actual_primitive_contraction g c hc u₂ v₂ u₁ h₂).mp hx₁))
theorem actual_primitive_ordinate_mod_support (u v₁ v₂ : ℚ[X])
    (h₁ : u ∣ (X^(2*g+1)+C c)-v₁^2) (h₂ : u ∣ (X^(2*g+1)+C c)-v₂^2)
    (he : primitiveAffineIdeal g c u v₁ = primitiveAffineIdeal g c u v₂) :
    u ∣ v₁-v₂ := by
  have hh := (actual_primitive_ideal_frame g c hc u v₁ v₁ 1 h₁).mpr
    ⟨0,1,by simp,rfl⟩
  rw [he] at hh
  obtain ⟨r,s,hr,hs⟩ := (actual_primitive_ideal_frame g c hc u v₂ v₁ 1 h₂).mp hh
  refine ⟨r,?_⟩
  rw [← hs,mul_one] at hr
  exact sub_eq_iff_eq_add.mpr hr
theorem actual_reduced_primitive_unique (u₁ v₁ u₂ v₂ : ℚ[X])
    (hm₁ : u₁.Monic) (hm₂ : u₂.Monic)
    (hv₁ : v₁ = 0 ∨ v₁.natDegree < u₁.natDegree)
    (hv₂ : v₂ = 0 ∨ v₂.natDegree < u₂.natDegree)
    (h₁ : u₁ ∣ (X^(2*g+1)+C c)-v₁^2) (h₂ : u₂ ∣ (X^(2*g+1)+C c)-v₂^2)
    (he : primitiveAffineIdeal g c u₁ v₁ = primitiveAffineIdeal g c u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hu := actual_primitive_support_unique g c hc u₁ v₁ u₂ v₂ hm₁ hm₂ h₁ h₂ he
  subst u₂
  refine ⟨rfl,?_⟩
  have hd := actual_primitive_ordinate_mod_support g c hc u₁ v₁ v₂ h₁ h₂ he
  apply sub_eq_zero.mp
  rcases hv₁ with h | h₁' <;> rcases hv₂ with h' | h₂'
  · simp only [h,h',sub_self]
  · apply eq_zero_of_dvd_of_natDegree_lt hd
    simpa only [h,zero_sub,natDegree_neg] using h₂'
  · apply eq_zero_of_dvd_of_natDegree_lt hd
    simpa only [h',sub_zero] using h₁'
  · exact eq_zero_of_dvd_of_natDegree_lt hd
      (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt_iff.mpr ⟨h₁',h₂'⟩))
end
end DotFaltMumford
end

-- FaltMumfordFixedSignDraft
section
open Polynomial
namespace DotFaltMumford
variable {K : Type*} [Field K]
def ReducedPair (g : ℕ) (f u v : K[X]) : Prop :=
  u.Monic ∧ u.natDegree ≤ g ∧
    (v = 0 ∨ v.natDegree < u.natDegree) ∧ Congruence f u v
theorem reduced_pair_neg (g : ℕ) (f u v : K[X]) (h : ReducedPair g f u v) :
    ReducedPair g f u (-v) := by
  rcases h with ⟨hu,hg,hv,hf⟩
  refine ⟨hu,hg,?_,?_⟩
  · simpa only [neg_eq_zero, Polynomial.natDegree_neg] using hv
  · simpa only [Congruence, neg_sq] using hf
theorem fixed_sign_pair_iff {f u v : K[X]} (h2 : (2 : K) ≠ 0) :
    (((u,v) : K[X] × K[X]) = (u,-v) ∧ Congruence f u v) ↔
      v = 0 ∧ u ∣ f := by
  constructor
  · rintro ⟨he, hf⟩
    have hv : v = -v := congrArg Prod.snd he
    have hv' : v+v = 0 := (congrArg (fun z => z+v) hv).trans (neg_add_cancel v)
    have h2v : (2 : K[X])*v = 0 := by rwa [two_mul]
    have h2p : (2 : K[X]) ≠ 0 := by
      intro h
      exact h2 (by simpa using congrArg (Polynomial.eval (0 : K)) h)
    have hz : v = 0 := (mul_eq_zero.mp h2v).resolve_left h2p
    refine ⟨hz, ?_⟩
    simpa [Congruence, hz] using hf
  · rintro ⟨rfl,hf⟩
    exact ⟨by simp, by simpa [Congruence] using hf⟩
theorem fixed_reduced_pair_iff {g : ℕ} {f u v : K[X]} (h2 : (2 : K) ≠ 0) :
    (ReducedPair g f u v ∧ ((u,v) : K[X] × K[X]) = (u,-v)) ↔
      u.Monic ∧ u.natDegree ≤ g ∧ v = 0 ∧ u ∣ f := by
  constructor
  · rintro ⟨⟨hu,hg,_,hf⟩,he⟩
    exact ⟨hu,hg,(fixed_sign_pair_iff h2).mp ⟨he,hf⟩⟩
  · rintro ⟨hu,hg,hv,hf⟩
    obtain ⟨he,hc⟩ := (fixed_sign_pair_iff h2).mpr ⟨hv,hf⟩
    exact ⟨⟨hu,hg,Or.inl hv,hc⟩,he⟩
end DotFaltMumford
end

-- FaltCantorReductionIterationDraft
section
open Polynomial
open scoped nonZeroDivisors Classical
namespace DotFaltMumford
theorem span_pair_add_multiple {B : Type*} [CommRing B] (p z k : B) :
    Ideal.span ({p,z+p*k} : Set B) = Ideal.span {p,z} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|h
    · exact Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inl rfl))
    · rw [Set.mem_singleton_iff.mp h]
      apply Ideal.add_mem
      · exact Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton _)))
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inl rfl)))
  · apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|h
    · exact Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inl rfl))
    · let J : Ideal B := Ideal.span {p,z+p*k}
      have hgen : z+p*k ∈ J := Ideal.subset_span
        (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton _)))
      have hp : p ∈ J := Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inl rfl))
      have hm : (z+p*k)-p*k ∈ J := J.sub_mem hgen (J.mul_mem_right _ hp)
      have he : (z+p*k)-p*k = x := by rw [Set.mem_singleton_iff.mp h]; ring
      exact he ▸ hm
theorem span_pair_first_of_dvd {B : Type*} [CommRing B] {p q z : B} (h : p ∣ q) :
    Ideal.span ({q,z} : Set B) ≤ Ideal.span {p,z} := by
  apply Ideal.span_le.mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl|h'
  · obtain ⟨a,rfl⟩ := h
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inl rfl)))
  · rw [Set.mem_singleton_iff.mp h']
    exact Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton _)))
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance cantorReductionAffineDedekind : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
theorem primitiveAffineIdeal_mod (u v : ℚ[X]) :
    primitiveAffineIdeal g c u (v % u) = primitiveAffineIdeal g c u v := by
  let i := algebraMap ℚ[X] (CurveAffineIntegers g c)
  let y := DotFaltAffineIntegral.yA (2*g+1) c
  have he : i v+y=(i (v % u)+y)+i u*i (v/u) := by
    have h := congrArg i (EuclideanDomain.mod_add_div v u)
    simp only [map_add,map_mul] at h
    linear_combination -h
  change Ideal.span ({i u,i (v % u)+y} : Set (CurveAffineIntegers g c)) = Ideal.span {i u,i v+y}
  rw [he]
  exact (span_pair_add_multiple (i u) (i (v % u)+y) (i (v/u))).symm
theorem primitiveAffineIdeal_normalize (u v : ℚ[X]) :
    primitiveAffineIdeal g c (normalize u) v = primitiveAffineIdeal g c u v := by
  let i := algebraMap ℚ[X] (CurveAffineIntegers g c)
  let y := DotFaltAffineIntegral.yA (2*g+1) c
  change Ideal.span ({i (normalize u),i v+y} : Set (CurveAffineIntegers g c)) =
    Ideal.span {i u,i v+y}
  exact le_antisymm
    (span_pair_first_of_dvd (map_dvd i (dvd_normalize_iff.mpr dvd_rfl)))
    (span_pair_first_of_dvd (map_dvd i (normalize_dvd_iff.mpr dvd_rfl)))
theorem primitiveAffineClass_mod (hc : c ≠ 0) (u v : ℚ[X]) :
    ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u (v % u)) =
      ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u v) :=
  congrArg ClassGroup.mk0 (Subtype.ext (primitiveAffineIdeal_mod g c u v))
theorem primitiveAffineClass_normalize (hc : c ≠ 0) (u v : ℚ[X]) :
    ClassGroup.mk0 (primitiveAffineIdealUnit g c hc (normalize u) v) =
      ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u v) :=
  congrArg ClassGroup.mk0 (Subtype.ext (primitiveAffineIdeal_normalize g c u v))
theorem congruence_mod (f u v : ℚ[X]) (h : u ∣ f-v^2) :
    u ∣ f-(v % u)^2 := by
  obtain ⟨a,ha⟩ := h
  have he : v-v % u=u*(v/u) := by linear_combination -(EuclideanDomain.mod_add_div v u)
  refine ⟨a+(v/u)*(v+v % u),?_⟩
  calc
    _ = (f-v^2)+(v-v % u)*(v+v % u) := by ring
    _ = _ := by rw [ha,he]; ring
theorem primitiveAffineClass_has_reduced_pair (hc : c ≠ 0)
    (u v : ℚ[X]) (hu : u ≠ 0) (h : u ∣ ((X^(2*g+1)+C c)-v^2)) :
    ∃ U V : ℚ[X], ReducedPair g (X^(2*g+1)+C c) U V ∧
      ClassGroup.mk0 (primitiveAffineIdealUnit g c hc U V) =
        ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u v) := by
  let f : ℚ[X] := X^(2*g+1)+C c
  have hfdeg : f.natDegree = 2*g+1 := DotFaltPolynomial.affine_degree (2*g+1) c
  have hf : Squarefree f := DotFaltPolynomial.affine_squarefree (2*g+1) c (by omega) hc
  have aux : ∀ n : ℕ, ∀ u v : ℚ[X], u.natDegree=n → u ≠ 0 → u ∣ f-v^2 →
      ∃ U V : ℚ[X], ReducedPair g f U V ∧
        ClassGroup.mk0 (primitiveAffineIdealUnit g c hc U V) =
          ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v hn hu hu'
      let r := v % u
      have hr : u ∣ f-r^2 := congruence_mod f u v hu'
      have hrSmall : r=0 ∨ r.natDegree<u.natDegree := by
        by_cases hD : u.natDegree=0
        · left
          have hUnit : IsUnit u := Polynomial.isUnit_iff_degree_eq_zero.mpr
            (by simp only [Polynomial.degree_eq_natDegree hu,hD,Nat.cast_zero])
          exact EuclideanDomain.mod_eq_zero.mpr (hUnit.dvd : u ∣ v)
        · exact Or.inr (Polynomial.natDegree_mod_lt v hD)
      by_cases hg : u.natDegree≤g
      · have hNorm : (normalize u).natDegree = u.natDegree := Polynomial.natDegree_normalize
        have hcon : Congruence f (normalize u) r := by
          unfold Congruence
          apply dvd_neg.mp
          simpa only [normalize_dvd_iff,neg_sub] using hr
        refine ⟨normalize u,r,⟨Polynomial.monic_normalize hu,by rwa [hNorm],?_,hcon⟩,?_⟩
        · rwa [hNorm]
        · exact (primitiveAffineClass_normalize g c hc u r).trans
            (primitiveAffineClass_mod g c hc u v)
      · obtain ⟨q,hq⟩ := hr
        have hq0 : q ≠ 0 := by
          intro hz
          have he : f=r^2 := sub_eq_zero.mp (by simpa only [hz,mul_zero] using hq)
          have hdeg := congrArg Polynomial.natDegree he
          rw [hfdeg, Polynomial.natDegree_pow] at hdeg
          omega
        have hrd : r.natDegree < u.natDegree := hrSmall.elim
          (fun hr0 => by rw [hr0,Polynomial.natDegree_zero]; omega) id
        have hqdeg : q.natDegree<n := by
          rw [← hn]
          exact complementary_support_degree_lt g f u r q hfdeg hq hu hq0
            (lt_of_not_ge hg) hrd
        have hqc : q ∣ f-(-r)^2 := ⟨u,by simpa only [neg_sq] using hq.trans (mul_comm _ _)⟩
        obtain ⟨U,V,hUV,hcl⟩ := ih q.natDegree hqdeg q (-r) rfl hq0 hqc
        exact ⟨U,V,hUV,hcl.trans ((cantor_complement_class_eq g c hc u r q hq0 hf hq).symm.trans
          (primitiveAffineClass_mod g c hc u v))⟩
  exact aux u.natDegree u v rfl hu h
theorem classGroup_has_reduced_affine_pair (hc : c ≠ 0)
    (γ : ClassGroup (CurveAffineIntegers g c)) :
    ∃ U V : ℚ[X], ReducedPair g (X^(2*g+1)+C c) U V ∧
      ClassGroup.mk0 (primitiveAffineIdealUnit g c hc U V) = γ := by
  obtain ⟨u,v,hu,hd,hJ,hclass⟩ := classGroup_has_primitive_affine_representative g c hc γ
  obtain ⟨U,V,hred,heq⟩ := primitiveAffineClass_has_reduced_pair g c hc u v hu hd
  exact ⟨U,V,hred,heq.trans hclass⟩
end
end DotFaltMumford
end

-- FaltActualReducedClassEquiv
section
open Polynomial
open scoped nonZeroDivisors
namespace DotFaltMumford
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
abbrev ActualReducedPairs := {p : ℚ[X] × ℚ[X] // ReducedPair g (((X : ℚ[X])^(2*g+1)+C c)) p.1 p.2}
def actualReducedClass (hc : c ≠ 0) (p : ActualReducedPairs g c) :
    ClassGroup (CurveAffineIntegers g c) :=
  ClassGroup.mk0 (primitiveAffineIdealUnit g c hc p.val.1 p.val.2)
theorem actualReducedClass_bijective (hc : c ≠ 0) :
    Function.Bijective (actualReducedClass g c hc) := by
  constructor
  · intro p q he
    obtain ⟨hpm,hpg,hpv,hpd⟩ := p.property
    obtain ⟨hqm,hqg,hqv,hqd⟩ := q.property
    have hd₁ : p.val.1 ∣ (((X : ℚ[X])^(2*g+1)+C c))-p.val.2^2 := by
      change p.val.1 ∣ p.val.2^2-(((X : ℚ[X])^(2*g+1)+C c)) at hpd
      simpa only [neg_sub] using dvd_neg.mpr hpd
    have hd₂ : q.val.1 ∣ (((X : ℚ[X])^(2*g+1)+C c))-q.val.2^2 := by
      change q.val.1 ∣ q.val.2^2-(((X : ℚ[X])^(2*g+1)+C c)) at hqd
      simpa only [neg_sub] using dvd_neg.mpr hqd
    have hf : Squarefree (((X : ℚ[X])^(2*g+1)+C c)) := DotFaltPolynomial.affine_squarefree (2*g+1) c (by omega) hc
    have hi := reduced_ideal_eq_of_class_eq g c hc p.val.1 q.val.1 p.val.2 q.val.2
      hpm.ne_zero hqm.ne_zero hd₁ hd₂ hf (by omega) he
    obtain ⟨hx,hy⟩ := actual_reduced_primitive_unique g c hc p.val.1 p.val.2 q.val.1 q.val.2
      hpm hqm hpv hqv hd₁ hd₂ hi
    exact Subtype.ext (Prod.ext hx hy)
  · intro γ
    obtain ⟨u,v,h,he⟩ := classGroup_has_reduced_affine_pair g c hc γ
    exact ⟨⟨(u,v),h⟩,he⟩
def actualReducedClassEquiv (hc : c ≠ 0) :
    ActualReducedPairs g c ≃ ClassGroup (CurveAffineIntegers g c) :=
  Equiv.ofBijective _ (actualReducedClass_bijective g c hc)
end
end DotFaltMumford
end

-- FaltReducedOrdinatePrimePowerDraft
section
open Polynomial
namespace DotFaltMumford
theorem ordinate_sign_of_common_prime_power {R : Type*} [CommRing R] [IsDomain R]
    {p f v w : R} (hp : Prime p) (h₂ : IsUnit (2 : R)) (hf : Squarefree f)
    (k : ℕ) (hv : p^k ∣ f-v^2) (hw : p^k ∣ f-w^2) :
    p^k ∣ v-w ∨ p^k ∣ v+w := by
  by_cases hpf : p ∣ f
  · have hk : k ≤ 1 := by
      by_contra! hk
      have hp₂ : p^2 ∣ f-v^2 := (pow_dvd_pow p (by omega : 2 ≤ k)).trans hv
      have hpv : p ∣ v := by
        have ha : p ∣ f-v^2 := by
          simpa only [pow_one] using (pow_dvd_pow p (by decide : 1 ≤ 2)).trans hp₂
        have hb : p ∣ v^2 := by
          simpa only [sub_sub_cancel] using dvd_sub hpf ha
        exact hp.dvd_of_dvd_pow hb
      have hf₂ : p^2 ∣ f := by
        have hv₂ : p^2 ∣ v^2 := pow_dvd_pow_of_dvd hpv 2
        simpa only [sub_add_cancel] using dvd_add hp₂ hv₂
      exact hp.not_unit (hf p (by simpa only [pow_two] using hf₂))
    interval_cases k
    · exact Or.inl (by simp)
    · have hv' : p ∣ f-v^2 := by simpa only [pow_one] using hv
      have hw' : p ∣ f-w^2 := by simpa only [pow_one] using hw
      simpa only [pow_one] using ordinate_sign_of_common_prime hp hv' hw'
  · by_cases hk : k=0
    · exact Or.inl (by simp [hk])
    have hwp : p ∣ f-w^2 := by
      simpa only [pow_one] using (pow_dvd_pow p (by omega : 1 ≤ k)).trans hw
    have hnw : ¬ p ∣ w := by
      intro h
      apply hpf
      have hw₂ : p ∣ w^2 := by
        rw [pow_two]
        exact h.trans (dvd_mul_right w w)
      simpa only [sub_add_cancel] using dvd_add hwp hw₂
    have hprod : p^k ∣ (v-w)*(v+w) := by
      rw [show (v-w)*(v+w)=(f-w^2)-(f-v^2) by ring]
      exact dvd_sub hw hv
    by_cases hminus : p ∣ v-w
    · apply Or.inl
      apply hp.pow_dvd_of_dvd_mul_right k _ hprod
      intro hplus
      have htw : p ∣ 2*w := by
        rw [show 2*w=(v+w)-(v-w) by ring]
        exact dvd_sub hplus hminus
      rcases hp.dvd_mul.mp htw with h|h
      · exact hp.not_unit (isUnit_of_dvd_unit h h₂)
      · exact hnw h
    · exact Or.inr (hp.pow_dvd_of_dvd_mul_left k hminus hprod)
theorem reduced_ordinate_eq_of_dvd_sub {K : Type*} [Field K] {u v w : K[X]}
    (hv : v=0 ∨ v.natDegree < u.natDegree)
    (hw : w=0 ∨ w.natDegree < u.natDegree) (h : u ∣ v-w) :
    v = w := by
  by_contra hn
  have hs : v-w ≠ 0 := sub_ne_zero.mpr hn
  have hle := natDegree_le_of_dvd h hs
  rcases hv with rfl|hv
  · rcases hw with rfl|hw
    · exact hn rfl
    · rw [zero_sub,natDegree_neg] at hle
      omega
  · rcases hw with rfl|hw
    · rw [sub_zero] at hle
      omega
    · have hb := natDegree_sub_le v w
      omega
end DotFaltMumford
end

-- FaltFixedSupportFiniteOrdinatesDraft
section
open Polynomial UniqueFactorizationMonoid
namespace DotFaltMumford
private theorem normal_of_factor {K : Type*} [Field K] [DecidableEq K] {u p : K[X]}
    (hp : p ∈ normalizedFactors u) : normalize p = p := by
  rw [normalizedFactors, Multiset.mem_map] at hp
  obtain ⟨q,_,rfl⟩ := hp
  exact normalize_idem q
theorem support_dvd_of_normalized_prime_powers {K : Type*} [Field K] [DecidableEq K]
    {u w : K[X]} (hu : u ≠ 0)
    (h : ∀ p ∈ normalizedFactors u, p^(normalizedFactors u).count p ∣ w) :
    u ∣ w := by
  classical
  by_cases hw : w = 0
  · simp [hw]
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hu hw, Multiset.le_iff_count]
  intro p
  by_cases hp : p ∈ normalizedFactors u
  · have hirr := (prime_of_normalized_factor p hp).irreducible
    have he := emultiplicity_eq_count_normalizedFactors hirr hw
    rw [normal_of_factor hp] at he
    simpa only [he,ENat.natCast_le_natCast] using
      (pow_dvd_iff_le_emultiplicity.mp (h p hp))
  · rw [Multiset.count_eq_zero.mpr hp]
    exact Nat.zero_le _
theorem fixed_support_reduced_ordinates_finite {K : Type*} [Field K] [DecidableEq K]
    (u f : K[X]) (hu : u ≠ 0) (hf : Squarefree f) (htwo : IsUnit (2 : K[X])) :
    Set.Finite {v : K[X] | (v = 0 ∨ v.natDegree < u.natDegree) ∧ u ∣ f-v^2} := by
  classical
  let V : Set K[X] := {v | (v = 0 ∨ v.natDegree < u.natDegree) ∧ u ∣ f-v^2}
  change V.Finite
  by_cases hV : V.Nonempty
  · obtain ⟨v₀,hv₀⟩ := hV
    let S := (normalizedFactors u).toFinset
    let powFactor (p : S) : K[X] := p.val ^ (normalizedFactors u).count p.val
    let sign (v : V) (p : S) : Bool := decide (powFactor p ∣ v.val-v₀)
    have hpower (p : S) : powFactor p ∣ u := by
      have hp : p.val ∈ normalizedFactors u := Multiset.mem_toFinset.mp p.property
      have hirr := (prime_of_normalized_factor p.val hp).irreducible
      apply pow_dvd_iff_le_emultiplicity.mpr
      rw [emultiplicity_eq_count_normalizedFactors hirr hu, normal_of_factor hp]
    have hsign (v : V) (p : S) :
        powFactor p ∣ v.val-v₀ ∨ powFactor p ∣ v.val+v₀ := by
      have hp : p.val ∈ normalizedFactors u := Multiset.mem_toFinset.mp p.property
      exact ordinate_sign_of_common_prime_power (prime_of_normalized_factor p.val hp)
        htwo hf _ ((hpower p).trans v.property.2) ((hpower p).trans hv₀.2)
    have hinj : Function.Injective sign := by
      intro v w hvw
      apply Subtype.ext
      apply reduced_ordinate_eq_of_dvd_sub v.property.1 w.property.1
      apply support_dvd_of_normalized_prime_powers hu
      intro p hp
      let pp : S := ⟨p,Multiset.mem_toFinset.mpr hp⟩
      change powFactor pp ∣ v.val-w.val
      have hEq : sign v pp = sign w pp := congrFun hvw pp
      by_cases hv : powFactor pp ∣ v.val-v₀
      · have hw : powFactor pp ∣ w.val-v₀ := by simpa [sign,hv,eq_comm] using hEq
        convert dvd_sub hv hw using 1 <;> ring
      · have hw : ¬ powFactor pp ∣ w.val-v₀ := by simpa [sign,hv,eq_comm] using hEq
        convert dvd_sub ((hsign v pp).resolve_left hv) ((hsign w pp).resolve_left hw)
          using 1 <;> ring
    letI : Finite V := Finite.of_injective sign hinj
    exact Set.toFinite V
  · rw [Set.not_nonempty_iff_eq_empty.mp hV]
    exact Set.finite_empty
end DotFaltMumford
end
