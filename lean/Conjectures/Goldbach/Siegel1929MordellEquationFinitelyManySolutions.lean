import Mathlib
import Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.ThueSource
import Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.IndexForm

open scoped Matrix
open Polynomial NumberField

namespace SiegelMordellOffline

private noncomputable def cubic {R : Type*} [Ring R] (x y : R) : R[X] := X^3-C (3*x)*X-C (2*y)

private theorem cubic_degree {R : Type*} [Ring R] [Nontrivial R] (x y : R) :
    (cubic x y).natDegree = 3 := by
  have h₁ : (C (3*x) * X : R[X]).natDegree < (X^3 : R[X]).natDegree := by
    have := natDegree_C_mul_le (3*x) (X : R[X]); simp only [natDegree_X] at this
    rw [natDegree_X_pow]; omega
  have h₂ : (cubic x y + C (2*y)).natDegree = 3 := by
    unfold cubic
    rw [sub_add_cancel, natDegree_sub_eq_left_of_natDegree_lt h₁, natDegree_X_pow]
  unfold cubic at *
  rw [natDegree_sub_eq_left_of_natDegree_lt (q := C (2*y)) (by
    rw [natDegree_C, natDegree_sub_eq_left_of_natDegree_lt h₁, natDegree_X_pow]; decide),
    natDegree_sub_eq_left_of_natDegree_lt h₁,natDegree_X_pow]

private theorem cubic_monic {R : Type*} [Ring R] [Nontrivial R] (x y : R) : (cubic x y).Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one 3 (cubic_degree x y).le ?_
  simp [cubic, coeff_X_pow]

private theorem int_root_of_reducible (x y : ℤ) (h : ¬Irreducible (cubic (x:ℚ) (y:ℚ))) :
    ∃ z : ℤ, z^3-3*x*z-2*y=0 := by
  obtain ⟨r,hr⟩ : ∃ r : ℚ, IsRoot (cubic (x:ℚ) (y:ℚ)) r := by
    by_contra! hn
    exact h (irreducible_of_degree_le_three_of_not_isRoot (by simp [cubic_degree]) hn)
  have hrCalc : r^3 - (3*(x:ℚ))*r - 2*(y:ℚ) = 0 := by
    change eval r _ = _ at hr
    simpa only [cubic,eval_sub,eval_mul,eval_C,eval_pow,eval_X] using hr
  have hir : IsIntegral ℤ r := by
    refine ⟨cubic x y,cubic_monic x y,?_⟩
    unfold cubic
    rw [eval₂_sub, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_C, eval₂_X_pow]
    push_cast
    exact hrCalc
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hir
  change (z:ℚ)=r at hz
  use z
  rw [←hz] at hrCalc
  exact_mod_cast hrCalc

private theorem tracePowerDiscriminant {K : Type*} [Field K] [Algebra ℚ K] (u : K)
    (b : Module.Basis (Fin 3) ℚ K) (hb : ∀ i, b i = u ^ (i:ℕ)) (x y : ℤ)
    (h : u^3 = (3*(x:ℚ)) • u + (2*(y:ℚ)) • (1:K)) :
    Algebra.trace ℚ K u = 0 ∧ Algebra.discr ℚ (fun i : Fin 3 => u ^ (i:ℕ)) =
      108*((x:ℚ)^3 - (y:ℚ)^2) := by
  have hb0 : b 0 = 1 := by simpa using hb 0
  have hb1 : b 1 = u := by simpa using hb 1
  have hb2 : b 2 = u^2 := hb 2
  let M : Matrix (Fin 3) (Fin 3) ℚ := !![0,0,2*(y:ℚ); 1,0,3*(x:ℚ); 0,1,0]
  have hv (j : Fin 3) : u * b j = ∑ i : Fin 3, (M i j) • b i := by
    rw [Fin.sum_univ_three]
    fin_cases j
    · change u * b 0 = (0:ℚ) • b 0 + (1:ℚ) • b 1 + (0:ℚ) • b 2
      simp [hb0,hb1]
    · change u * b 1 = (0:ℚ) • b 0 + (0:ℚ) • b 1 + (1:ℚ) • b 2
      simp [hb1,hb2,pow_two]
    · change u * b 2 = (2*(y:ℚ)) • b 0 + (3*(x:ℚ)) • b 1 + (0:ℚ) • b 2
      rw [hb0,hb1,hb2,zero_smul,add_zero,mul_comm u (u^2),←pow_succ]
      exact h.trans (add_comm _ _)
  have hM : Algebra.leftMulMatrix b u = M := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, hv j]
    simp [Finsupp.single_apply]
  have ht0 : Algebra.trace ℚ K (1:K) = 3 := by
    rw [←map_one (algebraMap ℚ K), Algebra.trace_algebraMap_of_basis b]
    norm_num
  have ht1 : Algebra.trace ℚ K u = 0 := by
    rw [Algebra.trace_eq_matrix_trace b, hM]
    norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_three, M]
  have ht2 : Algebra.trace ℚ K (u^2) = 6*(x:ℚ) := by
    rw [Algebra.trace_eq_matrix_trace b, map_pow,hM,pow_two]
    norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, M]
    ring
  have ht3 : Algebra.trace ℚ K (u^3) = 6*(y:ℚ) := by
    rw [h,map_add,map_smul,map_smul,ht1,ht0]
    simp only [smul_eq_mul]; ring
  have h4 : u^4 = (3*(x:ℚ)) • (u^2) + (2*(y:ℚ)) • u := by
    rw [show u^4 = u^3*u by ring,h,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,pow_two]
  have ht4 : Algebra.trace ℚ K (u^4) = 18*(x:ℚ)^2 := by
    rw [h4,map_add,map_smul,map_smul,ht2,ht1]
    simp only [smul_eq_mul]; ring
  refine ⟨ht1,?_⟩
  rw [Algebra.discr_def, Matrix.det_fin_three]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply,←pow_add]
  norm_num [ht0,ht1,ht2,ht3,ht4]
  ring


private theorem cubic_coeffs (x y : ℤ) :
    (cubic (x:ℚ) (y:ℚ)).coeff 1 = -3*(x:ℚ) ∧
    (cubic (x:ℚ) (y:ℚ)).coeff 0 = -2*(y:ℚ) := by
  constructor <;> simp [cubic,coeff_X_pow]

private theorem cubic_injective : Function.Injective (fun xy : ℤ × ℤ => cubic (xy.1:ℚ) (xy.2:ℚ)) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  have hx := congrArg (fun f : ℚ[X] => f.coeff 1) h
  have hy := congrArg (fun f : ℚ[X] => f.coeff 0) h
  change (cubic (x:ℚ) (y:ℚ)).coeff 1 = (cubic (x':ℚ) (y':ℚ)).coeff 1 at hx
  change (cubic (x:ℚ) (y:ℚ)).coeff 0 = (cubic (x':ℚ) (y':ℚ)).coeff 0 at hy
  rw [(cubic_coeffs x y).1,(cubic_coeffs x' y').1] at hx
  rw [(cubic_coeffs x y).2,(cubic_coeffs x' y').2] at hy
  apply Prod.ext
  · exact_mod_cast (by linarith : (x:ℚ)=(x':ℚ))
  · exact_mod_cast (by linarith : (y:ℚ)=(y':ℚ))

private theorem witness_cubic_field (x y : ℤ) (hir : Irreducible (cubic (x:ℚ) (y:ℚ))) :
    ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : FiniteDimensional ℚ K) (u : K),
      Module.finrank ℚ K = 3 ∧ IsIntegral ℤ u ∧ minpoly ℚ u = cubic (x:ℚ) (y:ℚ) ∧
      Algebra.trace ℚ K u = 0 ∧
      Algebra.discr ℚ (fun i : Fin 3 => u ^ (i:ℕ)) = 108*((x:ℚ)^3 - (y:ℚ)^2) := by
  let f := cubic (x:ℚ) (y:ℚ)
  have hmon : f.Monic := cubic_monic _ _
  have hdeg : f.natDegree=3 := cubic_degree _ _
  have hd : f.degree ≠ 0 := by rw [degree_eq_natDegree hmon.ne_zero,hdeg]; norm_num
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) f hd
  have hzInt : IsIntegral ℚ z := ⟨f,hmon,hz⟩
  have hfz : minpoly ℚ z = f := (minpoly.eq_of_irreducible_of_monic hir hz hmon).symm
  let K := IntermediateField.adjoin ℚ {z}
  let pb := IntermediateField.adjoin.powerBasis hzInt
  let u : K := pb.gen
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hzInt
  have hp : pb.dim=3 := by change (minpoly ℚ z).natDegree=_; rw [hfz,hdeg]
  have hRank : Module.finrank ℚ K=3 := pb.finrank.trans hp
  let b : Module.Basis (Fin 3) ℚ K := pb.basis.reindex (finCongr hp)
  have hb (i : Fin 3) : b i = u^(i:ℕ) := by
    simp [b,u,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  have hzC : (u : AlgebraicClosure ℚ) = z := rfl
  have hu : aeval u f = 0 := by
    apply Subtype.val_injective
    change K.val (aeval u f) = K.val (0:K)
    rw [←Polynomial.aeval_algHom_apply, map_zero]
    change aeval (u : AlgebraicClosure ℚ) f = 0
    rwa [hzC]
  have huf : minpoly ℚ u = f := (minpoly.eq_of_irreducible_of_monic hir hu hmon).symm
  have huc : u^3-(algebraMap ℚ K (3*(x:ℚ)))*u - algebraMap ℚ K (2*(y:ℚ)) = 0 := by
    simpa only [f,cubic,map_sub,map_mul,map_pow,aeval_X,aeval_C] using hu
  have huInt : IsIntegral ℤ u := by
    refine ⟨cubic x y,cubic_monic _ _,?_⟩
    rw [cubic, eval₂_sub,eval₂_sub,eval₂_mul,eval₂_C,eval₂_X,eval₂_C,eval₂_X_pow]
    simpa using huc
  have hpow : u^3 = (3*(x:ℚ)) • u+(2*(y:ℚ)) • (1:K) := by
    rw [Algebra.smul_def,Algebra.smul_def,mul_one]
    linear_combination huc
  have ⟨htr,hdis⟩ := tracePowerDiscriminant u b hb x y hpow
  exact ⟨K,inferInstance,u,hRank,huInt,huf,htr,hdis⟩


private noncomputable def intBasis3 (K : Type*) [Field K] [NumberField K]
    (h : Module.finrank ℚ K=3) : Module.Basis (Fin 3) ℤ (𝓞 K) :=
  Module.finBasisOfFinrankEq ℤ (𝓞 K) ((NumberField.RingOfIntegers.rank K).trans h)

private theorem integral_index_discr (K : Type*) [Field K] [NumberField K]
    (b : Module.Basis (Fin 3) ℤ (𝓞 K)) (β : 𝓞 K) :
    Algebra.discr ℚ (fun i : Fin 3 => (β:K)^(i:ℕ)) =
      (((b.toMatrix (fun i : Fin 3 => β^(i:ℕ))).det : ℤ) : ℚ)^2 * (NumberField.discr K : ℚ) := by
  classical
  let c : Module.Basis (Fin 3) ℚ K := b.localizationLocalization ℚ (nonZeroDivisors ℤ) K
  let v : Fin 3 → K := fun i => (β:K)^(i:ℕ)
  let M : Matrix (Fin 3) (Fin 3) ℤ := b.toMatrix (fun i : Fin 3 => β^(i:ℕ))
  have hM : c.toMatrix v = M.map (Int.castRingHom ℚ) := by
    ext i j
    simp only [Matrix.map_apply,Module.Basis.toMatrix_apply,M]
    change (c.repr ((β:K)^(j:ℕ))) i = (Int.castRingHom ℚ) ((b.repr (β^(j:ℕ))) i)
    have he : algebraMap (𝓞 K) K (β^(j:ℕ)) = (β:K)^(j:ℕ) := map_pow _ _ _
    rw [←he]
    exact Module.Basis.localizationLocalization_repr_algebraMap ℚ (nonZeroDivisors ℤ) K b _ _
  have hc : Algebra.discr ℚ c = (NumberField.discr K : ℚ) := by
    dsimp [c]
    rw [Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) (Rₘ := ℚ) (Sₘ := K) b,
      NumberField.discr_eq_discr K b]
    rfl
  have hopen := c.toMatrix_map_vecMul v
  calc
    _ = Algebra.discr ℚ (c ᵥ* ((c.toMatrix v).map (algebraMap ℚ K))) := congrArg (Algebra.discr ℚ) hopen.symm
    _ = (c.toMatrix v).det^2 * Algebra.discr ℚ c := Algebra.discr_of_matrix_vecMul c _
    _ = _ := by
      rw [hc,hM]
      change ((Int.castRingHom ℚ).mapMatrix M).det ^ 2 * _ = _
      rw [←RingHom.map_det]
      rfl

private theorem index_le (K : Type*) [Field K] [NumberField K]
    (b : Module.Basis (Fin 3) ℤ (𝓞 K)) (β : 𝓞 K) (D : ℤ) (hD : D ≠ 0)
    (h : Algebra.discr ℚ (fun i : Fin 3 => (β:K)^(i:ℕ)) = (D : ℚ)) :
    let index := (b.toMatrix (fun i : Fin 3 => β^(i:ℕ))).det
    index ≠ 0 ∧ |index| ≤ |D| ∧ |NumberField.discr K| ≤ |D| := by
  dsimp only
  rw [integral_index_discr K b β] at h
  let a := (b.toMatrix (fun i : Fin 3 => β^(i:ℕ))).det
  have hh : a^2*NumberField.discr K=D := by exact_mod_cast h
  have absLE (d : ℤ) (hd : d ∣ D) : |d| ≤ |D| := by
    rw [←Int.natCast_natAbs d,←Int.natCast_natAbs D,Int.ofNat_le]
    exact Int.natAbs_le_of_dvd_ne_zero hd hD
  refine ⟨?_, absLE a ⟨a*NumberField.discr K, by rw [←hh]; ring⟩,
      absLE (NumberField.discr K) ⟨a^2,by rw [←hh]; ring⟩⟩
  intro h0
  apply hD
  rw [←hh,show a=0 from h0]; simp


private abbrev CubicFld := {K : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ K}

private theorem mordell_irreducible_finite (k : ℤ) (hk : k ≠ 0)
    (finite_beta : ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = 3 → ∀ (b : Module.Basis (Fin 3) ℤ (𝓞 K)) (B : ℤ),
      Set.Finite {β : 𝓞 K | Algebra.trace ℚ K (β:K)=0 ∧
        (b.toMatrix (fun i : Fin 3 => β^(i:ℕ))).det ≠ 0 ∧
        |(b.toMatrix (fun i : Fin 3 => β^(i:ℕ))).det| ≤ B}) :
    Set.Finite {xy : ℤ × ℤ | xy.2^2 = xy.1^3+k ∧ Irreducible (cubic (xy.1:ℚ) (xy.2:ℚ))} := by
  classical
  let D : ℤ := -108*k
  let B : ℤ := |D|
  have hD : D ≠ 0 := mul_ne_zero (by norm_num) hk
  let S : Set CubicFld := {K | 
    letI : NumberField K.1 := @NumberField.mk _ _ inferInstance K.2
    |NumberField.discr K.1| ≤ B ∧ Module.finrank ℚ K.1=3}
  have hS : S.Finite := (NumberField.finite_of_discr_bdd (AlgebraicClosure ℚ) D.natAbs).subset (fun K hK => by
    rw [Int.natCast_natAbs]
    exact hK.1)
  let polys (K : CubicFld) (hK : K ∈ S) : Set ℚ[X] :=
    letI : NumberField K.1 := @NumberField.mk _ _ inferInstance K.2
    let b := intBasis3 K.1 hK.2
    (fun β : 𝓞 K.1 => minpoly ℚ (β:K.1)) ''
      {β : 𝓞 K.1 | Algebra.trace ℚ K.1 (β:K.1)=0 ∧
        (b.toMatrix (fun i : Fin 3 => β^(i:ℕ))).det ≠ 0 ∧
        |(b.toMatrix (fun i : Fin 3 => β^(i:ℕ))).det| ≤ B}
  have hFins : (⋃ K ∈ S, polys K ‹_›).Finite := hS.biUnion' (fun K hK => by
    letI : NumberField K.1 := @NumberField.mk _ _ inferInstance K.2
    exact (finite_beta K.1 hK.2 (intBasis3 K.1 hK.2) B).image _)
  refine Set.Finite.of_injOn ?_ cubic_injective.injOn hFins
  rintro ⟨x,y⟩ ⟨hxy,hir⟩
  change y^2=x^3+k at hxy
  change Irreducible (cubic (x:ℚ) (y:ℚ)) at hir
  obtain ⟨K,hKFin,u,hRank,huInt,huf,htr,hdisc⟩ := witness_cubic_field x y hir
  letI : NumberField K := @NumberField.mk _ _ inferInstance hKFin
  let β : 𝓞 K := ⟨u,huInt⟩
  let E : CubicFld := ⟨K,hKFin⟩
  let b : Module.Basis (Fin 3) ℤ (𝓞 K) := intBasis3 K hRank
  have hxyQ : (y:ℚ)^2=(x:ℚ)^3+(k:ℚ) := by exact_mod_cast hxy
  have hDβ : Algebra.discr ℚ (fun i : Fin 3 => (β:K)^(i:ℕ)) = (D:ℚ) := by
    change Algebra.discr ℚ (fun i : Fin 3 => u^(i:ℕ)) = _
    rw [hdisc,hxyQ]; dsimp [D]; push_cast; ring
  have hIndex := index_le K b β D hD hDβ
  have hE : E ∈ S := ⟨hIndex.2.2,hRank⟩
  refine Set.mem_iUnion.mpr ⟨E,Set.mem_iUnion.mpr ⟨hE,?_⟩⟩
  exact ⟨β,⟨htr,hIndex.1,hIndex.2.1⟩,huf⟩

private theorem reducible_root_finite (k : ℤ) (hk : k ≠ 0) :
    Set.Finite {xy : ℤ × ℤ | xy.2^2 = xy.1^3 + k ∧
      ∃ z : ℤ, z^3 - 3*xy.1*z - 2*xy.2 = 0} := by
  let D : ℤ := -108*k
  let B : ℤ := |D|
  have hD : D ≠ 0 := mul_ne_zero (by norm_num) hk
  have hB : 0 ≤ B := abs_nonneg _
  let f : ℤ × ℤ → ℤ × ℤ := fun zc =>
    ((3*zc.1^2-zc.2)/3, zc.1*(zc.2-2*zc.1^2)/2)
  refine (((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B)).image f).subset ?_
  rintro ⟨x,y⟩ ⟨hxy,z,hz⟩
  change y^2=x^3+k at hxy
  change z^3-3*x*z-2*y=0 at hz
  let b : ℤ := z^2-3*x
  let A : ℤ := z^2-4*b
  let C : ℤ := b+2*z^2
  have hy : z*b = 2*y := by dsimp [b]; linear_combination hz
  have hdisc : A*C^2=D := by
    dsimp [A,C,b,D]
    have he := congrArg (fun a : ℤ => a^2) hy
    dsimp [b] at he
    linear_combination -27*he - 108*hxy
  have habs (n : ℤ) (hn : n ∣ D) : |n| ≤ B := by
    dsimp [B]
    rw [←Int.natCast_natAbs n, ←Int.natCast_natAbs D, Int.ofNat_le]
    exact Int.natAbs_le_of_dvd_ne_zero hn hD
  have hA : |A| ≤ B := habs A ⟨C^2,hdisc.symm⟩
  have hC : |C| ≤ B := habs C ⟨A*C,by rw [←hdisc]; ring⟩
  have hzsq : z^2 ≤ B := by
    have he : A+4*C=9*z^2 := by dsimp [A,C]; ring
    have ha' := (le_abs_self A).trans hA
    have hc' := (le_abs_self C).trans hC
    omega
  have hzn : |z| ≤ B := by
    by_cases hz0 : z = 0
    · simpa [hz0] using hB
    · have hz1 : 1 ≤ |z| := by have := abs_pos.mpr hz0; omega
      calc
        |z| = |z| * 1 := (mul_one _).symm
        _ ≤ |z| * |z| := mul_le_mul_of_nonneg_left hz1 (abs_nonneg _)
        _ = z ^ 2 := by rw [←pow_two, sq_abs]
        _ ≤ B := hzsq
  refine ⟨(z,C), ⟨abs_le.mp hzn,abs_le.mp hC⟩,?_⟩
  have hx' : 3*z^2-C=3*x := by dsimp[C,b];ring
  have hy' : z*(C-2*z^2)=2*y := by dsimp [C]; rw [add_sub_cancel_right,hy]
  dsimp [f]; rw [hx',hy']
  congr 1 <;> omega

private theorem mordell_complete (k : ℤ) (hk : k ≠ 0)
    (finite_beta : ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = 3 → ∀ (b : Module.Basis (Fin 3) ℤ (𝓞 K)) (B : ℤ),
      Set.Finite {β : 𝓞 K | Algebra.trace ℚ K (β:K)=0 ∧
        (b.toMatrix (fun i : Fin 3 => β^(i:ℕ))).det ≠ 0 ∧
        |(b.toMatrix (fun i : Fin 3 => β^(i:ℕ))).det| ≤ B}) :
    Set.Finite {xy : ℤ × ℤ | xy.2^2 = xy.1^3+k} := by
  classical
  refine ((reducible_root_finite k hk).union (mordell_irreducible_finite k hk finite_beta)).subset ?_
  rintro ⟨x,y⟩ hxy
  by_cases hir : Irreducible (cubic (x:ℚ) (y:ℚ))
  · exact Or.inr ⟨hxy,hir⟩
  · exact Or.inl ⟨hxy,int_root_of_reducible x y hir⟩

end SiegelMordellOffline


theorem Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions : (letI := Classical.propDecidable;
∀ k : ℤ, k ≠ 0 → Set.Finite {xy : ℤ × ℤ | xy.2 ^ 2 = xy.1 ^ 3 + k}) := by
  intro k hk
  have hThue : MordellIndex.thueStatement := Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.ThueSource
  refine SiegelMordellOffline.mordell_complete k hk ?_
  intro K _ _ hd b B
  simpa only [MordellIndex.index] using MordellIndex.finite_index_bounded hThue hd b B
