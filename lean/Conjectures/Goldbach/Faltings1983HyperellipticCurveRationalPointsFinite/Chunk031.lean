import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk030

-- FaltCertificateUnitBox
section
open MvPolynomial
open scoped BigOperators
namespace DotFaltReciprocity
theorem mvPolynomial_eval_unit_box
    {R S σ : Type*} [CommRing R] [CommRing S] [Fintype σ]
    (e : R →+* S) (ν : RingSeminorm S) (hν : ν 1≤1)
    (x : σ → S) (hx : ∀ i,ν (x i)≤1) (P : MvPolynomial σ R) :
    ν (P.eval₂ e x)≤∑ a ∈ P.support, ν (e (P.coeff a)) := by
  classical
  rw [MvPolynomial.eval₂_eq']
  have hprod (U : Finset σ) (a : σ →₀ ℕ) : ν (∏ i ∈ U, x i^(a i))≤1 := by
    induction U using Finset.induction_on with
    | empty => simp [hν]
    | insert i U hi ih =>
      rw [Finset.prod_insert hi]
      have hp := (map_pow_le_pow' hν (x i) (a i)).trans
        ((pow_le_pow_left₀ (apply_nonneg _ _) (hx i) _).trans_eq (one_pow _))
      exact (map_mul_le_mul ν _ _).trans
        (by simpa only [one_mul] using mul_le_mul hp ih (apply_nonneg _ _) zero_le_one)
  let f := fun (a : σ →₀ ℕ) => e (P.coeff a)*(∏ i, x i^(a i))
  have hsum (U : Finset (σ →₀ ℕ)) : ν (∑ a ∈ U, f a)≤∑ a ∈ U,ν (f a) := by
    induction U using Finset.induction_on with
    | empty => simp
    | insert a U ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha]
      exact (map_add_le_add ν _ _).trans (add_le_add le_rfl ih)
  refine (hsum P.support).trans (Finset.sum_le_sum (fun a _ => ?_))
  exact (map_mul_le_mul ν _ _).trans (mul_le_of_le_one_right (apply_nonneg _ _) (hprod _ _))
theorem eval_certificate_unit_box
    {R S σ ι : Type*} [CommRing R] [CommRing S] [Fintype σ] [Fintype ι] [Nonempty ι]
    (e : R →+* S) (ν : RingSeminorm S) (hν : ν 1≤1)
    (x : σ → S) (hx : ∀ i,ν (x i)≤1)
    (f w : ι → MvPolynomial σ R) (P : MvPolynomial σ R) (n : ℕ)
    (hcert : P^n=∑ i, w i*f i) (hunit : ν ((P.eval₂ e x)^n)=1) :
    let D := 1+∑ i,∑ a ∈ (w i).support,ν (e ((w i).coeff a))
    ∃ i, D⁻¹≤ν ((f i).eval₂ e x) := by
  classical
  intro D
  have hD : 0<D := by
    dsimp [D]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
  have hsum : ∑ i, ν ((w i).eval₂ e x)≤D :=
    (Finset.sum_le_sum fun i _ => mvPolynomial_eval_unit_box e ν hν x hx (w i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hE := congrArg (eval₂Hom e x) hcert
  simp only [map_pow,map_sum,map_mul] at hE
  change (P.eval₂ e x)^n=∑ i, (w i).eval₂ e x*(f i).eval₂ e x at hE
  have hh : ν (∑ i, (w i).eval₂ e x*(f i).eval₂ e x)=1 := by rw [←hE]; exact hunit
  obtain ⟨i,_,hi⟩ := residual_norm_lower_of_certificate ν Finset.univ Finset.univ_nonempty
    (fun i => (w i).eval₂ e x) (fun i => (f i).eval₂ e x) D hD hsum hh
  exact ⟨i,hi⟩
end DotFaltReciprocity
end

-- FaltCertificateBoundedBox
section
open MvPolynomial
open scoped BigOperators
namespace DotFaltReciprocity
theorem mvPolynomial_eval_bounded_box
    {R S σ : Type*} [CommRing R] [CommRing S] [Fintype σ]
    (e : R →+* S) (ν : RingSeminorm S) (hν : ν 1≤1)
    (M : ℝ) (hM : 1≤M)
    (x : σ → S) (hx : ∀ i,ν (x i)≤M) (P : MvPolynomial σ R) :
    ν (P.eval₂ e x)≤∑ a ∈ P.support, ν (e (P.coeff a))*(∏ i, M^(a i)) := by
  classical
  rw [MvPolynomial.eval₂_eq']
  have hMl : 0≤M := zero_le_one.trans hM
  have hprod (U : Finset σ) (a : σ →₀ ℕ) :
      ν (∏ i ∈ U,x i^(a i))≤∏ i ∈ U,M^(a i) := by
    induction U using Finset.induction_on with
    | empty => simp [hν]
    | insert i U hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi]
      have hp := (map_pow_le_pow' hν (x i) (a i)).trans
        (pow_le_pow_left₀ (apply_nonneg _ _) (hx i) _)
      exact (map_mul_le_mul ν _ _).trans
        (mul_le_mul hp ih (apply_nonneg _ _) (pow_nonneg hMl _))
  let f := fun (a : σ →₀ ℕ) => e (P.coeff a)*(∏ i, x i^(a i))
  have hsum (U : Finset (σ →₀ ℕ)) : ν (∑ a ∈ U, f a)≤∑ a ∈ U,ν (f a) := by
    induction U using Finset.induction_on with
    | empty => simp
    | insert a U ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha]
      exact (map_add_le_add ν _ _).trans (add_le_add le_rfl ih)
  refine (hsum P.support).trans (Finset.sum_le_sum fun a _ => ?_)
  exact (map_mul_le_mul ν _ _).trans (mul_le_mul_of_nonneg_left (hprod _ _) (apply_nonneg _ _))
theorem eval_certificate_bounded_box
    {R S σ ι : Type*} [CommRing R] [CommRing S] [Fintype σ] [Fintype ι] [Nonempty ι]
    (e : R →+* S) (ν : RingSeminorm S) (hν : ν 1≤1) (M : ℝ) (hM : 1≤M)
    (x : σ → S) (hx : ∀ i,ν (x i)≤M)
    (f w : ι → MvPolynomial σ R) (P : MvPolynomial σ R) (n : ℕ)
    (hcert : P^n=∑ i, w i*f i) (hunit : ν ((P.eval₂ e x)^n)=1) :
    let D := 1+∑ i,∑ a ∈ (w i).support,ν (e ((w i).coeff a))*(∏ j, M^(a j))
    ∃ i, D⁻¹≤ν ((f i).eval₂ e x) := by
  classical
  intro D
  have hD : 0<D := by
    dsimp [D]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (apply_nonneg _ _) (Finset.prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans hM) _))
  have hsum : ∑ i, ν ((w i).eval₂ e x)≤D :=
    (Finset.sum_le_sum fun i _ => mvPolynomial_eval_bounded_box e ν hν M hM x hx (w i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hE := congrArg (eval₂Hom e x) hcert
  simp only [map_pow,map_sum,map_mul] at hE
  change (P.eval₂ e x)^n=∑ i, (w i).eval₂ e x*(f i).eval₂ e x at hE
  have hh : ν (∑ i, (w i).eval₂ e x*(f i).eval₂ e x)=1 := by rw [←hE]; exact hunit
  obtain ⟨i,_,hi⟩ := residual_norm_lower_of_certificate ν Finset.univ Finset.univ_nonempty
    (fun i => (w i).eval₂ e x) (fun i => (f i).eval₂ e x) D hD hsum hh
  exact ⟨i,hi⟩
end DotFaltReciprocity
end

-- FaltAffineResidualBoundedBox
section
open Polynomial
open scoped BigOperators
namespace DotFaltIncidence
open DotFaltReciprocity
set_option maxHeartbeats 1500000 in
theorem affine_uniform_residual_gauss_bounded_box
    (g A B : ℕ) (hg : 0<g) (c : ℚ) (hc : c≠0)
    (νQ : ℚ → ℝ) (hνQ : ∀ q,0≤νQ q) (M₀ : ℝ) (hM₀ : 1≤M₀) :
    ∃ d : ℕ, ∃ l u : ℝ, 0<l ∧
      ∀ (K : Type) [NormedField K] [CharZero K] (hK : ∀ q : ℚ, ‖(q:K)‖=νQ q)
        (x : RecipFamilyVars A B → K),
        (∀ i, ‖x i‖≤M₀) → (∃ j : Fin (A+1) ⊕ Fin (B+1), ‖x (Sum.inr j)‖=1) →
        MvPolynomial.aeval x (affineFamilyCurve g A B c)=0 →
        let u' := x (Sum.inl false)
        let v' := x (Sum.inl true)
        let a : K[X] := ∑ i : Fin (A+1), monomial i.val (x (Sum.inr (Sum.inl i)))
        let b : K[X] := ∑ i : Fin (B+1), monomial i.val (x (Sum.inr (Sum.inr i)))
        let q : (K[X])[X] := C (C v')+(X-C (C u'))*(X^g+C (X:K[X]))
        ∃ r : (K[X])[X], r.Monic ∧
          q^2-(X^(2*g+1)+C (C (c:K)))=(X-C (C u'))*r ∧
          let Det := Algebra.norm (K[X]) (AdjoinRoot.mk r (a.map C+b.map C*q))
          Det.natDegree≤d ∧ l≤Det.gaussNorm (normRingSeminorm K) 1 ∧ Det.gaussNorm (normRingSeminorm K) 1≤u := by
  classical
  obtain ⟨d,W,hW,hzero⟩ := affine_residual_coefficient_family_exact g A B hg c hc
  let σ := RecipFamilyVars A B
  let P := MvPolynomial σ ℚ
  let curve := affineFamilyCurve g A B c
  let f : Option (Fin (d+1)) → P := fun i => i.elim curve W
  have hcert (j : Fin (A+1) ⊕ Fin (B+1)) :
      ∃ n : ℕ,∃ w : Option (Fin (d+1)) → P,
        (MvPolynomial.X (Sum.inr j) : P)^n=∑ i,w i*f i := by
    apply ground_field_certificate_of_zero_locus (L:=AlgebraicClosure ℚ)
    intro x hx
    have hh := hzero (AlgebraicClosure ℚ) x (hx none) (fun i => hx (some i)) j
    simpa only [MvPolynomial.aeval_X] using hh
  choose n w hw using hcert
  let cost : P → ℝ := fun p => ∑ a ∈ p.support,νQ (p.coeff a)*(∏ i,M₀^(a i))
  have hcost (p : P) : 0≤cost p := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (hνQ _) (Finset.prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans hM₀) _)
  let D : (Fin (A+1) ⊕ Fin (B+1)) → ℝ := fun j => 1+∑ i, cost (w j i)
  have hD (j : Fin (A+1) ⊕ Fin (B+1)) : 0<D j := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _ => hcost (w j i)))
  let M := ∑ j,D j
  have hM : 0<M := Finset.sum_pos (fun j _ => hD j) Finset.univ_nonempty
  let U := ∑ i, cost (W i)
  have hU : 0≤U := Finset.sum_nonneg (fun i _ => hcost (W i))
  refine ⟨d,M⁻¹,U,inv_pos.mpr hM,?_⟩
  intro K _ _ hK x hx hx1 hcurve u' v' a b q
  obtain ⟨r,hr,hrEQ,hde,hcoe⟩ := hW K x hcurve
  let Det := Algebra.norm (K[X]) (AdjoinRoot.mk r (a.map C+b.map C*q))
  change Det.natDegree≤d at hde
  change ∀ i : Fin (d+1), Det.coeff i.val=MvPolynomial.aeval x (W i) at hcoe
  let ν := normRingSeminorm K
  let e := algebraMap ℚ K
  have hν : ν 1≤1 := by exact norm_one.le
  have hhK (z : ℚ) : ν (e z)=νQ z := hK z
  have hxν (i : σ) : ν (x i)≤M₀ := hx i
  obtain ⟨j,hj⟩ := hx1
  have hu : ν (((MvPolynomial.X (Sum.inr j):P).eval₂ e x)^(n j))=1 := by
    rw [MvPolynomial.eval₂_X]
    change ‖x (Sum.inr j)^(n j)‖=1
    rw [norm_pow,hj,one_pow]
  obtain ⟨i,hi⟩ := eval_certificate_bounded_box e ν hν M₀ hM₀ x hxν f (w j) _ (n j) (hw j) hu
  change (1+∑ i,∑ a∈(w j i).support,ν (e ((w j i).coeff a))*(∏ j,M₀^(a j)))⁻¹≤ν ((f i).eval₂ e x) at hi
  simp only [hhK] at hi
  have hi' : (D j)⁻¹≤ν (MvPolynomial.aeval x (f i)) := hi
  have hSel : ∃ i : Fin (d+1), (D j)⁻¹≤ν (Det.coeff i.val) := by
    cases i with
    | none =>
      change (D j)⁻¹≤ν (MvPolynomial.aeval x curve) at hi'
      rw [hcurve,map_zero] at hi'
      exact False.elim ((not_le_of_gt (inv_pos.mpr (hD j))) hi')
    | some i =>
      refine ⟨i,?_⟩
      rw [hcoe i]
      exact hi'
  obtain ⟨i,hi⟩ := hSel
  have hjM : D j≤M := Finset.single_le_sum (fun i _ => (hD i).le) (Finset.mem_univ j)
  have low : M⁻¹≤Det.gaussNorm ν 1 := by
    have hh := (inv_le_inv₀ hM (hD j)).2 hjM
    have hi' := le_gaussNorm ν Det (show (0:ℝ)≤1 by norm_num) i.val
    simp only [one_pow,mul_one] at hi'
    exact hh.trans (hi.trans hi')
  have up : Det.gaussNorm ν 1≤U := by
    obtain ⟨i,hGi⟩ := exists_eq_gaussNorm ν 1 Det
    rw [hGi,one_pow,mul_one]
    by_cases hi : i≤d
    · let j : Fin (d+1) := ⟨i,by omega⟩
      change ν (Det.coeff j.val)≤U
      rw [hcoe j]
      have hval := mvPolynomial_eval_bounded_box e ν hν M₀ hM₀ x hxν (W j)
      simp only [hhK] at hval
      exact hval.trans (Finset.single_le_sum (fun i _ => hcost (W i)) (Finset.mem_univ j))
    · rw [coeff_eq_zero_of_natDegree_lt (hde.trans_lt (lt_of_not_ge hi)),map_zero]
      exact hU
  exact ⟨r,hr,hrEQ,hde,low,up⟩
end DotFaltIncidence
end

-- FaltReciprocalResidualBoundedBox
section
open Polynomial
open scoped BigOperators
namespace DotFaltIncidence
open DotFaltReciprocity
set_option maxHeartbeats 1500000 in
theorem reciprocal_uniform_residual_gauss_bounded_box
    (g A B : ℕ) (hg : 0<g) (c : ℚ) (hc : c≠0)
    (νQ : ℚ → ℝ) (hνQ : ∀ q,0≤νQ q) (M₀ : ℝ) (hM₀ : 1≤M₀) :
    ∃ d : ℕ, ∃ l u : ℝ, 0<l ∧
      ∀ (K : Type) [NormedField K] [CharZero K] (hK : ∀ q : ℚ, ‖(q:K)‖=νQ q)
        (x : RecipFamilyVars A B → K),
        (∀ i, ‖x i‖≤M₀) → (∃ j : Fin (A+1) ⊕ Fin (B+1), ‖x (Sum.inr j)‖=1) →
        MvPolynomial.aeval x (recipFamilyCurve g A B c)=0 →
        let u' := x (Sum.inl false)
        let v' := x (Sum.inl true)
        let a : K[X] := ∑ i : Fin (A+1), monomial i.val (x (Sum.inr (Sum.inl i)))
        let b : K[X] := ∑ i : Fin (B+1), monomial i.val (x (Sum.inr (Sum.inr i)))
        let q : (K[X])[X] := C (C v')+C (X:K[X])*(X-C (C u'))
        ∃ r : (K[X])[X], r.Monic ∧
          C (C ((c:K)⁻¹))*((X+C (C (c:K))*X^(2*g+2))-q^2)=(X-C (C u'))*r ∧
          let Det := Algebra.norm (K[X]) (AdjoinRoot.mk r (a.map C+b.map C*q))
          Det.natDegree≤d ∧ l≤Det.gaussNorm (normRingSeminorm K) 1 ∧ Det.gaussNorm (normRingSeminorm K) 1≤u := by
  classical
  obtain ⟨d,W,hW,hzero⟩ := reciprocal_residual_coefficient_family_exact g A B hg c hc
  let σ := RecipFamilyVars A B
  let P := MvPolynomial σ ℚ
  let curve := recipFamilyCurve g A B c
  let f : Option (Fin (d+1)) → P := fun i => i.elim curve W
  have hcert (j : Fin (A+1) ⊕ Fin (B+1)) :
      ∃ n : ℕ,∃ w : Option (Fin (d+1)) → P,
        (MvPolynomial.X (Sum.inr j) : P)^n=∑ i,w i*f i := by
    apply ground_field_certificate_of_zero_locus (L:=AlgebraicClosure ℚ)
    intro x hx
    have hh := hzero (AlgebraicClosure ℚ) x (hx none) (fun i => hx (some i)) j
    simpa only [MvPolynomial.aeval_X] using hh
  choose n w hw using hcert
  let cost : P → ℝ := fun p => ∑ a ∈ p.support,νQ (p.coeff a)*(∏ i,M₀^(a i))
  have hcost (p : P) : 0≤cost p := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (hνQ _) (Finset.prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans hM₀) _)
  let D : (Fin (A+1) ⊕ Fin (B+1)) → ℝ := fun j => 1+∑ i, cost (w j i)
  have hD (j : Fin (A+1) ⊕ Fin (B+1)) : 0<D j := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _ => hcost (w j i)))
  let M := ∑ j,D j
  have hM : 0<M := Finset.sum_pos (fun j _ => hD j) Finset.univ_nonempty
  let U := ∑ i, cost (W i)
  have hU : 0≤U := Finset.sum_nonneg (fun i _ => hcost (W i))
  refine ⟨d,M⁻¹,U,inv_pos.mpr hM,?_⟩
  intro K _ _ hK x hx hx1 hcurve u' v' a b q
  obtain ⟨r,hr,hrEQ,hde,hcoe⟩ := hW K x hcurve
  let Det := Algebra.norm (K[X]) (AdjoinRoot.mk r (a.map C+b.map C*q))
  change Det.natDegree≤d at hde
  change ∀ i : Fin (d+1), Det.coeff i.val=MvPolynomial.aeval x (W i) at hcoe
  let ν := normRingSeminorm K
  let e := algebraMap ℚ K
  have hν : ν 1≤1 := by exact norm_one.le
  have hhK (z : ℚ) : ν (e z)=νQ z := hK z
  have hxν (i : σ) : ν (x i)≤M₀ := hx i
  obtain ⟨j,hj⟩ := hx1
  have hu : ν (((MvPolynomial.X (Sum.inr j):P).eval₂ e x)^(n j))=1 := by
    rw [MvPolynomial.eval₂_X]
    change ‖x (Sum.inr j)^(n j)‖=1
    rw [norm_pow,hj,one_pow]
  obtain ⟨i,hi⟩ := eval_certificate_bounded_box e ν hν M₀ hM₀ x hxν f (w j) _ (n j) (hw j) hu
  change (1+∑ i,∑ a∈(w j i).support,ν (e ((w j i).coeff a))*(∏ j,M₀^(a j)))⁻¹≤ν ((f i).eval₂ e x) at hi
  simp only [hhK] at hi
  have hi' : (D j)⁻¹≤ν (MvPolynomial.aeval x (f i)) := hi
  have hSel : ∃ i : Fin (d+1), (D j)⁻¹≤ν (Det.coeff i.val) := by
    cases i with
    | none =>
      change (D j)⁻¹≤ν (MvPolynomial.aeval x curve) at hi'
      rw [hcurve,map_zero] at hi'
      exact False.elim ((not_le_of_gt (inv_pos.mpr (hD j))) hi')
    | some i =>
      refine ⟨i,?_⟩
      rw [hcoe i]
      exact hi'
  obtain ⟨i,hi⟩ := hSel
  have hjM : D j≤M := Finset.single_le_sum (fun i _ => (hD i).le) (Finset.mem_univ j)
  have low : M⁻¹≤Det.gaussNorm ν 1 := by
    have hh := (inv_le_inv₀ hM (hD j)).2 hjM
    have hi' := le_gaussNorm ν Det (show (0:ℝ)≤1 by norm_num) i.val
    simp only [one_pow,mul_one] at hi'
    exact hh.trans (hi.trans hi')
  have up : Det.gaussNorm ν 1≤U := by
    obtain ⟨i,hGi⟩ := exists_eq_gaussNorm ν 1 Det
    rw [hGi,one_pow,mul_one]
    by_cases hi : i≤d
    · let j : Fin (d+1) := ⟨i,by omega⟩
      change ν (Det.coeff j.val)≤U
      rw [hcoe j]
      have hval := mvPolynomial_eval_bounded_box e ν hν M₀ hM₀ x hxν (W j)
      simp only [hhK] at hval
      exact hval.trans (Finset.single_le_sum (fun i _ => hcost (W i)) (Finset.mem_univ j))
    · rw [coeff_eq_zero_of_natDegree_lt (hde.trans_lt (lt_of_not_ge hi)),map_zero]
      exact hU
  exact ⟨r,hr,hrEQ,hde,low,up⟩
end DotFaltIncidence
end

-- FaltNormalizeSectionByCoeff
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [NormedField K]
theorem normalize_pair_by_coefficient (A B : K[X]) (h : A≠0 ∨ B≠0) :
    ∃ s : K, s≠0 ∧
      (∀ n, ‖(C s⁻¹*A).coeff n‖≤1) ∧
      (∀ n, ‖(C s⁻¹*B).coeff n‖≤1) ∧
      ((∃ n,(C s⁻¹*A).coeff n=1) ∨ (∃ n,(C s⁻¹*B).coeff n=1)) := by
  let v := normRingSeminorm K
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm v 1 A
  obtain ⟨j,hj⟩ := exists_eq_gaussNorm v 1 B
  simp only [one_pow,mul_one] at hi hj
  change A.gaussNorm v 1=‖A.coeff i‖ at hi
  change B.gaussNorm v 1=‖B.coeff j‖ at hj
  have ha (n : ℕ) : ‖A.coeff n‖≤‖A.coeff i‖ := by
    rw [←hi]
    have h0 := le_gaussNorm v A (show (0:ℝ)≤1 by norm_num) n
    rw [one_pow,mul_one] at h0
    change v (A.coeff n)≤_
    exact h0
  have hb (n : ℕ) : ‖B.coeff n‖≤‖B.coeff j‖ := by
    rw [←hj]
    have h0 := le_gaussNorm v B (show (0:ℝ)≤1 by norm_num) n
    rw [one_pow,mul_one] at h0
    change v (B.coeff n)≤_
    exact h0
  have step (s : K) (hs : s≠0) (F : K[X]) (hF : ∀ n,‖F.coeff n‖≤‖s‖) (k : ℕ) :
      ‖(C s⁻¹*F).coeff k‖≤1 := by
    rw [coeff_C_mul,norm_mul,norm_inv,←div_eq_inv_mul]
    exact (div_le_one (norm_pos_iff.mpr hs)).mpr (hF k)
  obtain ⟨s,haS,hbS,hcoeff⟩ :
      ∃ s : K, (∀ n,‖A.coeff n‖≤‖s‖) ∧ (∀ n,‖B.coeff n‖≤‖s‖) ∧
        ((∃ n,A.coeff n=s) ∨ (∃ n,B.coeff n=s)) := by
    by_cases hcomp : ‖B.coeff j‖ ≤ ‖A.coeff i‖
    · exact ⟨A.coeff i,ha,fun n => (hb n).trans hcomp,Or.inl ⟨i,rfl⟩⟩
    · exact ⟨B.coeff j,fun n => (ha n).trans (le_of_not_ge hcomp),hb,Or.inr ⟨j,rfl⟩⟩
  have hs : s≠0 := by
    intro he
    have hA : A=0 := Polynomial.ext fun n => by
      simpa only [coeff_zero] using norm_eq_zero.mp (le_antisymm (by simpa [he] using haS n) (norm_nonneg _))
    have hB : B=0 := Polynomial.ext fun n => by
      simpa only [coeff_zero] using norm_eq_zero.mp (le_antisymm (by simpa [he] using hbS n) (norm_nonneg _))
    exact h.elim (fun hz => hz hA) (fun hz => hz hB)
  refine ⟨s,hs,step s hs A haS,step s hs B hbS,?_⟩
  rcases hcoeff with ⟨n,hn⟩ | ⟨n,hn⟩
  · exact Or.inl ⟨n,by rw [coeff_C_mul,hn,inv_mul_cancel₀ hs]⟩
  · exact Or.inr ⟨n,by rw [coeff_C_mul,hn,inv_mul_cancel₀ hs]⟩
end DotFaltReciprocity
end

-- FaltReferencePencilNonzero
section
open Polynomial Set
namespace DotFaltIncidence
variable {K : Type*} [Field K] [IsAlgClosed K]
theorem exists_reference_pencil_det_ne_zero
    (g : ℕ) (c : K) (A B : K[X]) (hAB : A≠0 ∨ B≠0) :
    ∃ t : K,
      let q : K[X] := X^(g+1)+C t
      let F := q^2-(X^(2*g+1)+C c)
      F.Monic ∧ Algebra.norm K (AdjoinRoot.mk F (A+B*q))≠0 := by
  classical
  let f : K[X] := X^(2*g+1)+C c
  let N := A^2-B^2*f
  have hN : N≠0 := affine_section_norm_ne_zero g c A B hAB
  let D (x : K) : K[X] := (X+C (x^(g+1)))^2-C (f.eval x)
  have hD (x : K) : D x≠0 := by
    have hm := monic_X_add_C (x^(g+1))
    have hd : (C (f.eval x):K[X]).natDegree<((X+C (x^(g+1)))^2 : K[X]).natDegree := by
      rw [natDegree_pow,natDegree_X_add_C]
      simp
    exact Monic.ne_zero ((leadingCoeff_sub_of_degree_lt (degree_lt_degree hd)).trans (hm.pow 2))
  let bad := N.roots.toFinset.biUnion fun x => (D x).roots.toFinset
  obtain ⟨t,ht⟩ := Finset.exists_notMem bad
  let q : K[X] := X^(g+1)+C t
  let F := q^2-f
  have hq : q.Monic := monic_X_pow_add_C t (by omega)
  have hdeg : f.natDegree<(q^2).natDegree := by
    dsimp only [f,q]
    rw [natDegree_X_pow_add_C,natDegree_pow,natDegree_X_pow_add_C]
    omega
  have hF : F.Monic := (leadingCoeff_sub_of_degree_lt (degree_lt_degree hdeg)).trans (hq.pow 2)
  refine ⟨t,hF,residual_det_ne_zero F (A+B*q) hF (IsAlgClosed.splits _) ?_⟩
  intro x hx hbad
  have hqF : (q.eval x)^2=f.eval x := by
    apply sub_eq_zero.mp
    simpa only [F,eval_sub,eval_pow] using hx
  have hAB : A.eval x+B.eval x*q.eval x=0 := by simpa only [eval_add,eval_mul] using hbad
  have hNx : N.eval x=0 := by
    have ha : A.eval x=-(B.eval x*q.eval x) := eq_neg_of_add_eq_zero_left hAB
    rw [show N=A^2-B^2*f from rfl,eval_sub,eval_mul,eval_pow,eval_pow,ha,←hqF]
    ring
  have hDt : (D x).eval t=0 := by
    have hqv : q.eval x=t+x^(g+1) := by simp [q,add_comm]
    rw [hqv] at hqF
    simp only [D,eval_sub,eval_pow,eval_add,eval_X,eval_C,hqF,sub_self]
  exact ht (Finset.mem_biUnion.mpr ⟨x,by simpa only [Multiset.mem_toFinset,mem_roots hN,IsRoot.def] using hNx,
    by simpa only [Multiset.mem_toFinset,mem_roots (hD x),IsRoot.def] using hDt⟩)
end DotFaltIncidence
end

-- FaltReferenceDeterminantFamily
section
open Polynomial
open scoped BigOperators
namespace DotFaltIncidence
open DotFaltReciprocity
theorem reference_determinant_coefficient_family (g A B : ℕ) (c : ℚ) :
    ∃ d : ℕ, ∃ W : Fin (d+1) → MvPolynomial (RecipFamilyVars A B) ℚ,
      (∀ (K : Type) [Field K] [CharZero K] (x : RecipFamilyVars A B → K),
        let a : K[X] := ∑ i : Fin (A+1), monomial i.val (x (Sum.inr (Sum.inl i)))
        let b : K[X] := ∑ i : Fin (B+1), monomial i.val (x (Sum.inr (Sum.inr i)))
        let q : (K[X])[X] := X^(g+1)+C (X:K[X])
        let r := q^2-(X^(2*g+1)+C (C (c:K)))
        let Det := Algebra.norm (K[X]) (AdjoinRoot.mk r (a.map C+b.map C*q))
        Det.natDegree≤d ∧ ∀ i : Fin (d+1), Det.coeff i.val=MvPolynomial.aeval x (W i)) ∧
      ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : RecipFamilyVars A B → K),
        (∀ i, MvPolynomial.aeval x (W i)=0) →
        ∀ j : Fin (A+1) ⊕ Fin (B+1), x (Sum.inr j)=0 := by
  classical
  let σ := RecipFamilyVars A B
  let R := MvPolynomial σ ℚ
  let a : R[X] := ∑ i : Fin (A+1), monomial i.val (MvPolynomial.X (Sum.inr (Sum.inl i)))
  let b : R[X] := ∑ i : Fin (B+1), monomial i.val (MvPolynomial.X (Sum.inr (Sum.inr i)))
  let q : (R[X])[X] := X^(g+1)+C (X:R[X])
  let r := q^2-(X^(2*g+1)+C (C (MvPolynomial.C c)))
  have hq : q.Monic := monic_X_pow_add_C _ (by omega)
  have hdeg : (X^(2*g+1)+C (C (MvPolynomial.C c)) : (R[X])[X]).natDegree<(q^2).natDegree := by
    dsimp [q]
    rw [natDegree_X_pow_add_C,hq.natDegree_pow,natDegree_X_pow_add_C]
    omega
  have hr : r.Monic := (leadingCoeff_sub_of_degree_lt (degree_lt_degree hdeg)).trans (hq.pow 2)
  let Det : R[X] := Algebra.norm (R[X]) (AdjoinRoot.mk r (a.map C+b.map C*q))
  let d := Det.natDegree
  let W := fun i : Fin (d+1) => Det.coeff i.val
  have htransfer (K : Type) [Field K] [CharZero K] (x : σ→K) :
      let a' : K[X] := ∑ i : Fin (A+1), monomial i.val (x (Sum.inr (Sum.inl i)))
      let b' : K[X] := ∑ i : Fin (B+1), monomial i.val (x (Sum.inr (Sum.inr i)))
      let q' : (K[X])[X] := X^(g+1)+C (X:K[X])
      let r' := q'^2-(X^(2*g+1)+C (C (c:K)))
      Det.map (MvPolynomial.aeval x).toRingHom =
        Algebra.norm (K[X]) (AdjoinRoot.mk r' (a'.map C+b'.map C*q')) := by
    intro a' b' q' r'
    let e : R →+* K := (MvPolynomial.aeval x).toRingHom
    let E := Polynomial.mapRingHom e
    have hEC (z : R) : E (C z)=C (e z) := Polynomial.map_C e
    have hEX : E (X:R[X])=X := Polynomial.map_X e
    have hEMap (f : R[X]) : (f.map C).map E=(f.map e).map C := by
      ext i
      simp only [coeff_map,hEC]
    have eX (j : σ) : e (MvPolynomial.X j)=x j := MvPolynomial.aeval_X x j
    have hEa : a.map e=a' := by
      simp only [a,a',Polynomial.map_sum,Polynomial.map_monomial,eX]
    have hEb : b.map e=b' := by
      simp only [b,b',Polynomial.map_sum,Polynomial.map_monomial,eX]
    have hq : q.map E=q' := by simp only [q,q',Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C,hEX]
    have hec : e (MvPolynomial.C c)=(c:K) := MvPolynomial.aeval_C x c
    have hrE : r.map E=r' := by simp only [r,r',Polynomial.map_add,Polynomial.map_sub,
      Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,hEC,hq,hec]
    have h := map_norm_mk_ring E r (a.map C+b.map C*q) hr
    rw [hrE] at h
    simp only [Polynomial.map_add,Polynomial.map_mul,hEMap,hEa,hEb,hq] at h
    exact h
  refine ⟨d,W,?_,?_⟩
  · intro K _ _ x a' b' q' r' P
    have h := htransfer K x
    change Det.map (MvPolynomial.aeval x).toRingHom=P at h
    rw [←h]
    exact ⟨natDegree_map_le,fun i => coeff_map _ _⟩
  · intro K _ _ _ x hW j
    let e : R →+* K := (MvPolynomial.aeval x).toRingHom
    have hh : Det.map e=0 := by
      ext i
      rw [coeff_map,coeff_zero]
      by_cases hi : i≤d
      · exact hW ⟨i,by omega⟩
      · exact (coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi)) ▸ map_zero e
    by_contra hj
    have hsec : a.map e≠0 ∨ b.map e≠0 := by
      by_contra! h
      cases j with
      | inl i =>
        have hi := congrArg (fun p : K[X] => p.coeff i.val) h.1
        rw [coeff_map,coeff_zero] at hi
        have hcoe : a.coeff i.val=MvPolynomial.X (Sum.inr (Sum.inl i)) := by
          dsimp only [a]
          rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single i]
          · simp
          · intro j _ hj
            have hn : i.val≠j.val := fun he => hj (Fin.ext he.symm)
            simp [coeff_monomial,hn]
          · simp
        exact ‹¬x (Sum.inr (Sum.inl i))=0› (by
          rw [hcoe] at hi
          change MvPolynomial.aeval (R:=ℚ) x (MvPolynomial.X (Sum.inr (Sum.inl i)))=0 at hi
          rwa [MvPolynomial.aeval_X] at hi)
      | inr i =>
        have hi := congrArg (fun p : K[X] => p.coeff i.val) h.2
        rw [coeff_map,coeff_zero] at hi
        have hcoe : b.coeff i.val=MvPolynomial.X (Sum.inr (Sum.inr i)) := by
          dsimp only [b]
          rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single i]
          · simp
          · intro j _ hj
            have hn : i.val≠j.val := fun he => hj (Fin.ext he.symm)
            simp [coeff_monomial,hn]
          · simp
        exact ‹¬x (Sum.inr (Sum.inr i))=0› (by
          rw [hcoe] at hi
          change MvPolynomial.aeval (R:=ℚ) x (MvPolynomial.X (Sum.inr (Sum.inr i)))=0 at hi
          rwa [MvPolynomial.aeval_X] at hi)
    obtain ⟨t,_,hn⟩ := exists_reference_pencil_det_ne_zero g (c:K) (a.map e) (b.map e) hsec
    apply hn
    let E := (eval₂RingHom e t : R[X] →+* K)
    have hEC (z : R) : E (C z)=e z := by simp [E,eval₂_C]
    have hEX : E X=t := by simp [E,eval₂_X]
    have hEMap (f : R[X]) : (f.map C).map E=f.map e := by
      ext i
      simp only [coeff_map,hEC]
    have hc : e (MvPolynomial.C c)=(c:K) := MvPolynomial.aeval_C x c
    have h := map_norm_mk_ring E r (a.map C+b.map C*q) hr
    have h₀ : E Det=0 := by
      change Det.eval₂ e t=0
      rw [←eval_map,hh,eval_zero]
    change E Det=Algebra.norm K (AdjoinRoot.mk (r.map E) ((a.map C+b.map C*q).map E)) at h
    have hrE : r.map E=((X^(g+1)+C t)^2-(X^(2*g+1)+C (c:K))) := by
      simp only [r,q,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,
        Polynomial.map_X,Polynomial.map_C,hEC,hEX,hc]
    rw [hrE] at h
    simp only [q,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C,hEC,hEX,hc,hEMap,h₀] at h
    exact h.symm
end DotFaltIncidence
end

-- FaltReferenceUniformDetGauss
section
open Polynomial
open scoped BigOperators
namespace DotFaltIncidence
open DotFaltReciprocity
set_option maxHeartbeats 1500000 in
theorem reference_uniform_det_gauss
    (g A B : ℕ) (c : ℚ)
    (νQ : ℚ → ℝ) (hνQ : ∀ q,0≤νQ q) :
    ∃ d : ℕ, ∃ l u : ℝ, 0<l ∧
      ∀ (K : Type) [NormedField K] [CharZero K] (hK : ∀ q : ℚ, ‖(q:K)‖=νQ q)
        (x : RecipFamilyVars A B → K),
        (∀ i, ‖x i‖≤1) → (∃ j : Fin (A+1) ⊕ Fin (B+1), ‖x (Sum.inr j)‖=1) →
         let a : K[X] := ∑ i : Fin (A+1), monomial i.val (x (Sum.inr (Sum.inl i)))
        let b : K[X] := ∑ i : Fin (B+1), monomial i.val (x (Sum.inr (Sum.inr i)))
        let q : (K[X])[X] := X^(g+1)+C (X:K[X])
        let r := q^2-(X^(2*g+1)+C (C (c:K)))
        let Det := Algebra.norm (K[X]) (AdjoinRoot.mk r (a.map C+b.map C*q))
        Det.natDegree≤d ∧ l≤Det.gaussNorm (normRingSeminorm K) 1 ∧ Det.gaussNorm (normRingSeminorm K) 1≤u := by
  classical
  obtain ⟨d,W,hW,hzero⟩ := reference_determinant_coefficient_family g A B c
  let σ := RecipFamilyVars A B
  let P := MvPolynomial σ ℚ
  let f := W
  have hcert (j : Fin (A+1) ⊕ Fin (B+1)) :
      ∃ n : ℕ,∃ w : Fin (d+1) → P,
        (MvPolynomial.X (Sum.inr j) : P)^n=∑ i,w i*f i := by
    apply ground_field_certificate_of_zero_locus (L:=AlgebraicClosure ℚ)
    intro x hx
    have hh := hzero (AlgebraicClosure ℚ) x hx j
    simpa only [MvPolynomial.aeval_X] using hh
  choose n w hw using hcert
  let cost : P → ℝ := fun p => ∑ a ∈ p.support,νQ (p.coeff a)
  have hcost (p : P) : 0≤cost p := Finset.sum_nonneg (fun _ _ => hνQ _)
  let D : (Fin (A+1) ⊕ Fin (B+1)) → ℝ := fun j => 1+∑ i, cost (w j i)
  have hD (j : Fin (A+1) ⊕ Fin (B+1)) : 0<D j := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _ => hcost (w j i)))
  let M := ∑ j,D j
  have hM : 0<M := Finset.sum_pos (fun j _ => hD j) Finset.univ_nonempty
  let U := ∑ i, cost (W i)
  have hU : 0≤U := Finset.sum_nonneg (fun i _ => hcost (W i))
  refine ⟨d,M⁻¹,U,inv_pos.mpr hM,?_⟩
  intro K _ _ hK x hx hx1 a b q r Det
  obtain ⟨hde,hcoe⟩ := hW K x
  change Det.natDegree≤d at hde
  change ∀ i : Fin (d+1), Det.coeff i.val=MvPolynomial.aeval x (W i) at hcoe
  let ν := normRingSeminorm K
  let e := algebraMap ℚ K
  have hν : ν 1≤1 := by exact norm_one.le
  have hhK (z : ℚ) : ν (e z)=νQ z := hK z
  have hxν (i : σ) : ν (x i)≤1 := hx i
  obtain ⟨j,hj⟩ := hx1
  have hu : ν (((MvPolynomial.X (Sum.inr j):P).eval₂ e x)^(n j))=1 := by
    rw [MvPolynomial.eval₂_X]
    change ‖x (Sum.inr j)^(n j)‖=1
    rw [norm_pow,hj,one_pow]
  obtain ⟨i,hi⟩ := eval_certificate_unit_box e ν hν x hxν f (w j) _ (n j) (hw j) hu
  change (1+∑ i,∑ a∈(w j i).support,ν (e ((w j i).coeff a)))⁻¹≤ν ((f i).eval₂ e x) at hi
  simp only [hhK] at hi
  have hi' : (D j)⁻¹≤ν (MvPolynomial.aeval x (f i)) := hi
  have hiDet : (D j)⁻¹≤ν (Det.coeff i.val) := by rw [hcoe i]; exact hi'
  have hjM : D j≤M := Finset.single_le_sum (fun i _ => (hD i).le) (Finset.mem_univ j)
  have low : M⁻¹≤Det.gaussNorm ν 1 := by
    have hh := (inv_le_inv₀ hM (hD j)).2 hjM
    have hi' := le_gaussNorm ν Det (show (0:ℝ)≤1 by norm_num) i.val
    simp only [one_pow,mul_one] at hi'
    exact hh.trans (hiDet.trans hi')
  have up : Det.gaussNorm ν 1≤U := by
    obtain ⟨i,hGi⟩ := exists_eq_gaussNorm ν 1 Det
    rw [hGi,one_pow,mul_one]
    by_cases hi : i≤d
    · let j : Fin (d+1) := ⟨i,by omega⟩
      change ν (Det.coeff j.val)≤U
      rw [hcoe j]
      have hval := mvPolynomial_eval_unit_box e ν hν x hxν (W j)
      simp only [hhK] at hval
      exact hval.trans (Finset.single_le_sum (fun i _ => hcost (W i)) (Finset.mem_univ j))
    · rw [coeff_eq_zero_of_natDegree_lt (hde.trans_lt (lt_of_not_ge hi)),map_zero]
      exact hU
  exact ⟨hde,low,up⟩
end DotFaltIncidence
end

-- FaltActualResidualUniformGauss
section
open Polynomial
open scoped BigOperators
namespace DotFaltIncidence
open DotFaltReciprocity
def actualResidualVector {K : Type*} [Field K] (dA dB : ℕ) (x y : K)
    (A B : K[X]) : RecipFamilyVars dA dB → K
  | .inl false => x
  | .inl true => y
  | .inr (.inl i) => A.coeff i.val
  | .inr (.inr i) => B.coeff i.val
theorem sum_fin_monomial_coeff_of_degree_le {K : Type*} [Field K] (d : ℕ) (P : K[X])
    (h : P.natDegree≤d) :
    (∑ i:Fin (d+1),monomial i.val (P.coeff i.val))=P := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => monomial i (P.coeff i))]
  exact (P.as_sum_range' (d+1) (by omega)).symm
theorem actualResidualVector_norm_le {K : Type*} [NormedField K] (dA dB : ℕ)
    (x y : K) (A B : K[X]) (M : ℝ) (hx : ‖x‖≤M) (hy : ‖y‖≤M)
    (hA : ∀ i, ‖A.coeff i‖≤M) (hB : ∀ i, ‖B.coeff i‖≤M) :
    ∀ i,‖actualResidualVector dA dB x y A B i‖≤M := by
  rintro (b|i)
  · cases b <;> assumption
  · rcases i with (i|i)
    · exact hA i
    · exact hB i
theorem actualResidualVector_coeff_one {K : Type*} [NormedField K] (dA dB : ℕ)
    (x y : K) (A B : K[X]) (hA : A.natDegree≤dA) (hB : B.natDegree≤dB)
    (h : (∃ i,A.coeff i=1) ∨ (∃ i,B.coeff i=1)) :
    ∃ j : Fin (dA+1) ⊕ Fin (dB+1), ‖actualResidualVector dA dB x y A B (Sum.inr j)‖=1 := by
  rcases h with ⟨i,hi⟩|⟨i,hi⟩
  · have hi' : i≤A.natDegree := le_natDegree_of_ne_zero (by rw [hi]; exact one_ne_zero)
    exact ⟨Sum.inl ⟨i,by omega⟩,by simp only [actualResidualVector,hi,norm_one]⟩
  · have hi' : i≤B.natDegree := le_natDegree_of_ne_zero (by rw [hi]; exact one_ne_zero)
    exact ⟨Sum.inr ⟨i,by omega⟩,by simp only [actualResidualVector,hi,norm_one]⟩
theorem actual_affine_residual_gauss_uniform
    (g dA dB : ℕ) (hg : 0<g) (c : ℚ) (hc : c≠0)
    (νQ : ℚ → ℝ) (hνQ : ∀ q,0≤νQ q) (M : ℝ) (hM : 1≤M) :
    ∃ d : ℕ, ∃ l U : ℝ, 0<l ∧
      ∀ (K : Type) [NormedField K] [CharZero K] (_hK : ∀ q : ℚ, ‖(q:K)‖=νQ q)
        (x y : K) (A B : K[X]),
        ‖x‖≤M → ‖y‖≤M → A.natDegree≤dA → B.natDegree≤dB →
        (∀ i,‖A.coeff i‖≤1) → (∀ i,‖B.coeff i‖≤1) →
        ((∃ i,A.coeff i=1) ∨ (∃ i,B.coeff i=1)) →
        y^2=x^(2*g+1)+(c:K) →
        let q : (K[X])[X] := C (C y)+(X-C (C x))*(X^g+C (X:K[X]))
        ∃ r : (K[X])[X], r.Monic ∧
          q^2-(X^(2*g+1)+C (C (c:K)))=(X-C (C x))*r ∧
          let Det := Algebra.norm (K[X]) (AdjoinRoot.mk r (A.map C+B.map C*q))
          Det.natDegree≤d ∧ l≤Det.gaussNorm (normRingSeminorm K) 1 ∧ Det.gaussNorm (normRingSeminorm K) 1≤U := by
  obtain ⟨d,l,U,hl,hF⟩ := affine_uniform_residual_gauss_bounded_box g dA dB hg c hc νQ hνQ M hM
  refine ⟨d,l,U,hl,?_⟩
  intro K _ _ hK x y A B hx hy hAd hBd hA hB hunit hyc q
  let v := actualResidualVector dA dB x y A B
  have hv := actualResidualVector_norm_le dA dB x y A B M hx hy (fun i => (hA i).trans hM) (fun i => (hB i).trans hM)
  have hu := actualResidualVector_coeff_one dA dB x y A B hAd hBd hunit
  have hcurve : MvPolynomial.aeval v (affineFamilyCurve g dA dB c)=0 := by
    simp only [affineFamilyCurve,map_sub,map_add,map_pow,MvPolynomial.aeval_X,
      MvPolynomial.aeval_C,Algebra.algebraMap_self,Subsingleton.elim,sub_eq_zero]
    exact hyc
  have hz := hF K hK v hv hu hcurve
  have hAs := sum_fin_monomial_coeff_of_degree_le dA A hAd
  have hBs := sum_fin_monomial_coeff_of_degree_le dB B hBd
  simpa only [v,actualResidualVector,hAs,hBs] using hz
theorem actual_reciprocal_residual_gauss_uniform
    (g dA dB : ℕ) (hg : 0<g) (c : ℚ) (hc : c≠0)
    (νQ : ℚ → ℝ) (hνQ : ∀ q,0≤νQ q) (M : ℝ) (hM : 1≤M) :
    ∃ d : ℕ, ∃ l U : ℝ, 0<l ∧
      ∀ (K : Type) [NormedField K] [CharZero K] (_hK : ∀ q : ℚ, ‖(q:K)‖=νQ q)
        (x y : K) (A B : K[X]),
        ‖x‖≤M → ‖y‖≤M → A.natDegree≤dA → B.natDegree≤dB →
        (∀ i,‖A.coeff i‖≤1) → (∀ i,‖B.coeff i‖≤1) →
        ((∃ i,A.coeff i=1) ∨ (∃ i,B.coeff i=1)) →
        y^2=x+(c:K)*x^(2*g+2) →
        let q : (K[X])[X] := C (C y)+C (X:K[X])*(X-C (C x))
        ∃ r : (K[X])[X], r.Monic ∧
          C (C ((c:K)⁻¹))*((X+C (C (c:K))*X^(2*g+2))-q^2)=(X-C (C x))*r ∧
          let Det := Algebra.norm (K[X]) (AdjoinRoot.mk r (A.map C+B.map C*q))
          Det.natDegree≤d ∧ l≤Det.gaussNorm (normRingSeminorm K) 1 ∧ Det.gaussNorm (normRingSeminorm K) 1≤U := by
  obtain ⟨d,l,U,hl,hF⟩ := reciprocal_uniform_residual_gauss_bounded_box g dA dB hg c hc νQ hνQ M hM
  refine ⟨d,l,U,hl,?_⟩
  intro K _ _ hK x y A B hx hy hAd hBd hA hB hunit hyc q
  let v := actualResidualVector dA dB x y A B
  have hv := actualResidualVector_norm_le dA dB x y A B M hx hy (fun i => (hA i).trans hM) (fun i => (hB i).trans hM)
  have hu := actualResidualVector_coeff_one dA dB x y A B hAd hBd hunit
  have hcurve : MvPolynomial.aeval v (recipFamilyCurve g dA dB c)=0 := by
    simp only [recipFamilyCurve,map_sub,map_add,map_pow,map_mul,MvPolynomial.aeval_X,
      MvPolynomial.aeval_C,Algebra.algebraMap_self,Subsingleton.elim,sub_eq_zero]
    exact hyc
  have hz := hF K hK v hv hu hcurve
  have hAs := sum_fin_monomial_coeff_of_degree_le dA A hAd
  have hBs := sum_fin_monomial_coeff_of_degree_le dB B hBd
  simpa only [v,actualResidualVector,hAs,hBs] using hz
theorem actual_reference_det_gauss_uniform
    (g dA dB : ℕ) (c : ℚ)
    (νQ : ℚ → ℝ) (hνQ : ∀ q,0≤νQ q) :
    ∃ d : ℕ, ∃ l U : ℝ, 0<l ∧
    ∀ (K : Type) [NormedField K] [CharZero K] (_hK : ∀ q : ℚ, ‖(q:K)‖=νQ q)
      (A B : K[X]), A.natDegree≤dA → B.natDegree≤dB →
      (∀ i,‖A.coeff i‖≤1) → (∀ i,‖B.coeff i‖≤1) →
      ((∃ i,A.coeff i=1) ∨ (∃ i,B.coeff i=1)) →
      let q : (K[X])[X] := X^(g+1)+C (X:K[X])
      let r := q^2-(X^(2*g+1)+C (C (c:K)))
      let D := Algebra.norm (K[X]) (AdjoinRoot.mk r (A.map C+B.map C*q))
      D.natDegree≤d ∧ l≤D.gaussNorm (normRingSeminorm K) 1 ∧ D.gaussNorm (normRingSeminorm K) 1≤U := by
  obtain ⟨d,l,U,hl,hF⟩ := reference_uniform_det_gauss g dA dB c νQ hνQ
  refine ⟨d,l,U,hl,?_⟩
  intro K _ _ hK A B hAd hBd hA hB hunit q r D
  let v := actualResidualVector dA dB (0:K) (0:K) A B
  have hV := actualResidualVector_norm_le dA dB (0:K) 0 A B 1 (by simp) (by simp) hA hB
  have hU := actualResidualVector_coeff_one dA dB (0:K) 0 A B hAd hBd hunit
  have hz := hF K hK v hV hU
  have hAs := sum_fin_monomial_coeff_of_degree_le dA A hAd
  have hBs := sum_fin_monomial_coeff_of_degree_le dB B hBd
  simpa only [v,actualResidualVector,hAs,hBs] using hz
end DotFaltIncidence
end

-- FaltActualArchAffineDetLog
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity
theorem arch_actual_affine_principal_det_log_bound
    (g dA dB : ℕ) (hg : 0<g) (c : ℚ) (hc : c≠0)
    (M : ℝ) (hM : 1≤M) :
    ∃ E : ℝ, 0≤E ∧ ∀ (x y : ℂ) (A B : ℂ[X]),
      ‖x‖≤M → ‖y‖≤M → A.natDegree≤dA → B.natDegree≤dB →
      (∀ i,‖A.coeff i‖≤1) → (∀ i,‖B.coeff i‖≤1) →
      ((∃ i,A.coeff i=1) ∨ (∃ i,B.coeff i=1)) →
      y^2=x^(2*g+1)+(c:ℂ) → A.eval x+B.eval x*y≠0 →
      let q : (ℂ[X])[X] := C (C y)+(X-C (C x))*(X^g+C (X:ℂ[X]))
      let T := Algebra.norm (ℂ[X])
        (AdjoinRoot.mk (q^2-(X^(2*g+1)+C (C (c:ℂ)))) (A.map C+B.map C*q))
      |Real.log T.mahlerMeasure-Real.log ‖A.eval x+B.eval x*y‖|≤E := by
  obtain ⟨d,l,U,hl,hF⟩ := actual_affine_residual_gauss_uniform g dA dB hg c hc
    (fun q => ‖(q:ℂ)‖) (fun q => norm_nonneg _) M hM
  let l₀ := l/(2:ℝ)^d
  let U₀ := (d+1:ℕ)*U
  let E := max |Real.log l₀| |Real.log U₀|
  have hl₀ : 0<l₀ := by dsimp [l₀]; positivity
  refine ⟨E,(abs_nonneg _).trans (le_max_left _ _),?_⟩
  intro x y A B hx hy hAd hBd hA hB hu hcurve hne q T
  obtain ⟨r,hm,hrel,hD,hlo,hhi⟩ := hF ℂ (fun _ => rfl) x y A B
    hx hy hAd hBd hA hB hu hcurve
  let s := A.map C+B.map C*q
  let R := Algebra.norm (ℂ[X]) (AdjoinRoot.mk r s)
  have hRC : (C x : ℂ[X]) = C x := rfl
  have he (p : ℂ[X]) : (p.map C).eval (C x)=C (p.eval x) := by
    rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
  have hq : q.eval (C x)=C y := by simp [q]
  have hs : s.eval (C x)=C (A.eval x+B.eval x*y) := by
    simp only [s,eval_add,eval_mul,he,hq,map_add,map_mul]
  have hExtract : T.mahlerMeasure=‖A.eval x+B.eval x*y‖*R.mahlerMeasure := by
    dsimp only [T]
    rw [hrel]
    exact arch_mahler_extract_test (C x) r s hm _ hs
  obtain ⟨hml,hmu⟩ := gauss_mahler_comparable R d hD
  have hLower : l₀≤R.mahlerMeasure := (div_le_iff₀ (by positivity)).mpr (hlo.trans (by
    simpa only [mul_comm ((2:ℝ)^d)] using hml))
  have hUpper : R.mahlerMeasure≤U₀ := hmu.trans (mul_le_mul_of_nonneg_left hhi (by positivity))
  rw [hExtract,Real.log_mul (norm_ne_zero_iff.mpr hne) (hl₀.trans_le hLower).ne', add_sub_cancel_left]
  exact log_abs_le_of_pos_bounds l₀ U₀ R.mahlerMeasure hl₀ hLower hUpper
end DotFaltIncidence
end

-- FaltActualArchReciprocalAndReferenceDetLog
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity
theorem arch_actual_reciprocal_principal_det_log_bound
    (g dA dB : ℕ) (hg : 0<g) (c : ℚ) (hc : c≠0)
    (M : ℝ) (hM : 1≤M) :
    ∃ E : ℝ, 0≤E ∧ ∀ (x y : ℂ) (A B : ℂ[X]),
      ‖x‖≤M → ‖y‖≤M → A.natDegree≤dA → B.natDegree≤dB →
      (∀ i,‖A.coeff i‖≤1) → (∀ i,‖B.coeff i‖≤1) →
      ((∃ i,A.coeff i=1) ∨ (∃ i,B.coeff i=1)) →
      y^2=x+(c:ℂ)*x^(2*g+2) → A.eval x+B.eval x*y≠0 →
      let q : (ℂ[X])[X] := C (C y)+C (X:ℂ[X])*(X-C (C x))
      let T := Algebra.norm (ℂ[X])
        (AdjoinRoot.mk (C (C ((c:ℂ)⁻¹))*((X+C (C (c:ℂ))*X^(2*g+2))-q^2)) (A.map C+B.map C*q))
      |Real.log T.mahlerMeasure-Real.log ‖A.eval x+B.eval x*y‖|≤E := by
  obtain ⟨d,l,U,hl,hF⟩ := actual_reciprocal_residual_gauss_uniform g dA dB hg c hc
    (fun q => ‖(q:ℂ)‖) (fun q => norm_nonneg _) M hM
  let l₀ := l/(2:ℝ)^d
  let U₀ := (d+1:ℕ)*U
  let E := max |Real.log l₀| |Real.log U₀|
  have hl₀ : 0<l₀ := by dsimp [l₀]; positivity
  refine ⟨E,(abs_nonneg _).trans (le_max_left _ _),?_⟩
  intro x y A B hx hy hAd hBd hA hB hu hcurve hne q T
  obtain ⟨r,hm,hrel,hD,hlo,hhi⟩ := hF ℂ (fun _ => rfl) x y A B
    hx hy hAd hBd hA hB hu hcurve
  let s := A.map C+B.map C*q
  let R := Algebra.norm (ℂ[X]) (AdjoinRoot.mk r s)
  have hRC : (C x : ℂ[X]) = C x := rfl
  have he (p : ℂ[X]) : (p.map C).eval (C x)=C (p.eval x) := by
    rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
  have hq : q.eval (C x)=C y := by simp [q]
  have hs : s.eval (C x)=C (A.eval x+B.eval x*y) := by
    simp only [s,eval_add,eval_mul,he,hq,map_add,map_mul]
  have hExtract : T.mahlerMeasure=‖A.eval x+B.eval x*y‖*R.mahlerMeasure := by
    dsimp only [T]
    rw [hrel]
    exact arch_mahler_extract_test (C x) r s hm _ hs
  obtain ⟨hml,hmu⟩ := gauss_mahler_comparable R d hD
  have hLower : l₀≤R.mahlerMeasure := (div_le_iff₀ (by positivity)).mpr (hlo.trans (by
    simpa only [mul_comm ((2:ℝ)^d)] using hml))
  have hUpper : R.mahlerMeasure≤U₀ := hmu.trans (mul_le_mul_of_nonneg_left hhi (by positivity))
  rw [hExtract,Real.log_mul (norm_ne_zero_iff.mpr hne) (hl₀.trans_le hLower).ne', add_sub_cancel_left]
  exact log_abs_le_of_pos_bounds l₀ U₀ R.mahlerMeasure hl₀ hLower hUpper
theorem arch_actual_reference_det_log_bound
    (g dA dB : ℕ) (c : ℚ) :
    ∃ E : ℝ, 0≤E ∧ ∀ (A B : ℂ[X]),
      A.natDegree≤dA → B.natDegree≤dB →
      (∀ i,‖A.coeff i‖≤1) → (∀ i,‖B.coeff i‖≤1) →
      ((∃ i,A.coeff i=1) ∨ (∃ i,B.coeff i=1)) →
      let q : (ℂ[X])[X] := X^(g+1)+C (X:ℂ[X])
      let r := q^2-(X^(2*g+1)+C (C (c:ℂ)))
      let T := Algebra.norm (ℂ[X]) (AdjoinRoot.mk r (A.map C+B.map C*q))
      0<T.mahlerMeasure ∧ |Real.log T.mahlerMeasure|≤E := by
  obtain ⟨d,l,U,hl,hF⟩ := actual_reference_det_gauss_uniform g dA dB c
    (fun q => ‖(q:ℂ)‖) (fun q => norm_nonneg _)
  let l₀ := l/(2:ℝ)^d
  let U₀ := (d+1:ℕ)*U
  let E := max |Real.log l₀| |Real.log U₀|
  have hl₀ : 0<l₀ := by dsimp [l₀]; positivity
  refine ⟨E,(abs_nonneg _).trans (le_max_left _ _),?_⟩
  intro A B hAd hBd hA hB hu q r T
  obtain ⟨hD,hlo,hhi⟩ := hF ℂ (fun _ => rfl) A B hAd hBd hA hB hu
  obtain ⟨hml,hmu⟩ := gauss_mahler_comparable T d hD
  have hLower : l₀≤T.mahlerMeasure := (div_le_iff₀ (by positivity)).mpr (hlo.trans
    (by simpa only [mul_comm ((2:ℝ)^d)] using hml))
  have hUpper : T.mahlerMeasure≤U₀ := hmu.trans (mul_le_mul_of_nonneg_left hhi (by positivity))
  exact ⟨hl₀.trans_le hLower,log_abs_le_of_pos_bounds l₀ U₀ T.mahlerMeasure hl₀ hLower hUpper⟩
end DotFaltIncidence
end

-- FaltActualNormedAffineDetLog
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity
theorem normed_actual_affine_principal_det_log_bound
    (g dA dB : ℕ) (hg : 0<g) (c : ℚ) (hc : c≠0)
    (νQ : ℚ → ℝ) (hνQ : ∀ q,0≤νQ q) (M : ℝ) (hM : 1≤M) :
    ∃ E : ℝ, 0≤E ∧ ∀ (K : Type) [NormedField K] [CharZero K] (_hK : ∀ q : ℚ, ‖(q:K)‖=νQ q)
      (x y : K) (A B : K[X]),
      ‖x‖≤M → ‖y‖≤M → A.natDegree≤dA → B.natDegree≤dB →
      (∀ i,‖A.coeff i‖≤1) → (∀ i,‖B.coeff i‖≤1) →
      ((∃ i,A.coeff i=1) ∨ (∃ i,B.coeff i=1)) →
      y^2=x^(2*g+1)+(c:K) → A.eval x+B.eval x*y≠0 →
      let q : (K[X])[X] := C (C y)+(X-C (C x))*(X^g+C (X:K[X]))
      let T := Algebra.norm (K[X])
        (AdjoinRoot.mk (q^2-(X^(2*g+1)+C (C (c:K)))) (A.map C+B.map C*q))
      |Real.log (T.gaussNorm (normRingSeminorm K) 1)-Real.log ‖A.eval x+B.eval x*y‖|≤E := by
  obtain ⟨d,l,U,hl,hF⟩ := actual_affine_residual_gauss_uniform g dA dB hg c hc
    νQ hνQ M hM
  let E := max |Real.log l| |Real.log U|
  refine ⟨E,(abs_nonneg _).trans (le_max_left _ _),?_⟩
  intro K _ _ hK x y A B hx hy hAd hBd hA hB hu hcurve hne q T
  obtain ⟨r,hm,hrel,hD,hlo,hhi⟩ := hF K hK x y A B
    hx hy hAd hBd hA hB hu hcurve
  let s := A.map C+B.map C*q
  let R := Algebra.norm (K[X]) (AdjoinRoot.mk r s)
  have hRC : (C x : K[X]) = C x := rfl
  have he (p : K[X]) : (p.map C).eval (C x)=C (p.eval x) := by
    rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
  have hq : q.eval (C x)=C y := by simp [q]
  have hs : s.eval (C x)=C (A.eval x+B.eval x*y) := by
    simp only [s,eval_add,eval_mul,he,hq,map_add,map_mul]
  have hExtract : T.gaussNorm (normRingSeminorm K) 1=
      ‖A.eval x+B.eval x*y‖*R.gaussNorm (normRingSeminorm K) 1 := by
    dsimp only [T]
    rw [hrel]
    exact normed_gauss_norm_extract_test (C x) r s hm _ hs
  rw [hExtract,Real.log_mul (norm_ne_zero_iff.mpr hne) (hl.trans_le hlo).ne', add_sub_cancel_left]
  exact log_abs_le_of_pos_bounds l U (R.gaussNorm (normRingSeminorm K) 1) hl hlo hhi
end DotFaltIncidence
end

-- FaltActualNormedReciprocalAndReferenceDetLog
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity
theorem normed_actual_reciprocal_principal_det_log_bound
    (g dA dB : ℕ) (hg : 0<g) (c : ℚ) (hc : c≠0)
    (νQ : ℚ → ℝ) (hνQ : ∀ q, 0 ≤ νQ q)
    (M : ℝ) (hM : 1≤M) :
    ∃ E : ℝ, 0≤E ∧ ∀ (K : Type) [NormedField K] [CharZero K] (hK : ∀ q : ℚ, ‖(q:K)‖=νQ q) (x y : K) (A B : K[X]),
      ‖x‖≤M → ‖y‖≤M → A.natDegree≤dA → B.natDegree≤dB →
      (∀ i,‖A.coeff i‖≤1) → (∀ i,‖B.coeff i‖≤1) →
      ((∃ i,A.coeff i=1) ∨ (∃ i,B.coeff i=1)) →
      y^2=x+(c:K)*x^(2*g+2) → A.eval x+B.eval x*y≠0 →
      let q : (K[X])[X] := C (C y)+C (X:K[X])*(X-C (C x))
      let T := Algebra.norm (K[X])
        (AdjoinRoot.mk (C (C ((c:K)⁻¹))*((X+C (C (c:K))*X^(2*g+2))-q^2)) (A.map C+B.map C*q))
      |Real.log (T.gaussNorm (normRingSeminorm K) 1)-Real.log ‖A.eval x+B.eval x*y‖|≤E := by
  obtain ⟨d,l,U,hl,hF⟩ := actual_reciprocal_residual_gauss_uniform g dA dB hg c hc
    νQ hνQ M hM
  let E := max |Real.log l| |Real.log U|
  refine ⟨E,(abs_nonneg _).trans (le_max_left _ _),?_⟩
  intro K _ _ hK x y A B hx hy hAd hBd hA hB hu hcurve hne q T
  obtain ⟨r,hm,hrel,hD,hlo,hhi⟩ := hF K hK x y A B
    hx hy hAd hBd hA hB hu hcurve
  let s := A.map C+B.map C*q
  let R := Algebra.norm (K[X]) (AdjoinRoot.mk r s)
  have hRC : (C x : K[X]) = C x := rfl
  have he (p : K[X]) : (p.map C).eval (C x)=C (p.eval x) := by
    rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
  have hq : q.eval (C x)=C y := by simp [q]
  have hs : s.eval (C x)=C (A.eval x+B.eval x*y) := by
    simp only [s,eval_add,eval_mul,he,hq,map_add,map_mul]
  have hExtract : (T.gaussNorm (normRingSeminorm K) 1)=‖A.eval x+B.eval x*y‖*(R.gaussNorm (normRingSeminorm K) 1) := by
    dsimp only [T]
    rw [hrel]
    exact normed_gauss_norm_extract_test (C x) r s hm _ hs
  rw [hExtract,Real.log_mul (norm_ne_zero_iff.mpr hne) (hl.trans_le hlo).ne', add_sub_cancel_left]
  exact log_abs_le_of_pos_bounds l U (R.gaussNorm (normRingSeminorm K) 1) hl hlo hhi
theorem normed_actual_reference_det_log_bound
    (g dA dB : ℕ) (c : ℚ) (νQ : ℚ → ℝ) (hνQ : ∀ q, 0 ≤ νQ q) :
    ∃ E : ℝ, 0≤E ∧ ∀ (K : Type) [NormedField K] [CharZero K] (hK : ∀ q : ℚ, ‖(q:K)‖=νQ q) (A B : K[X]),
      A.natDegree≤dA → B.natDegree≤dB →
      (∀ i,‖A.coeff i‖≤1) → (∀ i,‖B.coeff i‖≤1) →
      ((∃ i,A.coeff i=1) ∨ (∃ i,B.coeff i=1)) →
      let q : (K[X])[X] := X^(g+1)+C (X:K[X])
      let r := q^2-(X^(2*g+1)+C (C (c:K)))
      let T := Algebra.norm (K[X]) (AdjoinRoot.mk r (A.map C+B.map C*q))
      0<(T.gaussNorm (normRingSeminorm K) 1) ∧ |Real.log (T.gaussNorm (normRingSeminorm K) 1)|≤E := by
  obtain ⟨d,l,U,hl,hF⟩ := actual_reference_det_gauss_uniform g dA dB c
    νQ hνQ
  let E := max |Real.log l| |Real.log U|
  refine ⟨E,(abs_nonneg _).trans (le_max_left _ _),?_⟩
  intro K _ _ hK A B hAd hBd hA hB hu q r T
  obtain ⟨hD,hlo,hhi⟩ := hF K hK A B hAd hBd hA hB hu
  exact ⟨hl.trans_le hlo, log_abs_le_of_pos_bounds l U (T.gaussNorm (normRingSeminorm K) 1) hl hlo hhi⟩
end DotFaltIncidence
end
