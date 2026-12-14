import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk005

-- FaltPencilDetSplitTestPoint
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem pencilDet_mul_relation (F G W : K[X]) (hF : F ≠ 0) (hG : G ≠ 0) :
    pencilDet (F * G) W = pencilDet F W * pencilDet G W := by
  let e := algebraMap K (AlgebraicClosure K)
  apply e.injective
  rw [map_mul, map_pencilDet_eq_rootEval e (F*G) W (mul_ne_zero hF hG) (IsAlgClosed.splits _),
    map_pencilDet_eq_rootEval e F W hF (IsAlgClosed.splits _),
    map_pencilDet_eq_rootEval e G W hG (IsAlgClosed.splits _), Polynomial.map_mul]
  unfold rootEval
  rw [roots_mul (mul_ne_zero (Polynomial.map_ne_zero hF) (Polynomial.map_ne_zero hG)),
    Multiset.map_add, Multiset.prod_add]
theorem pencilDet_split_test_point (x : K) (F W : K[X]) (hF : F ≠ 0) :
    pencilDet ((X - C x) * F) W = W.eval x * pencilDet F W := by
  rw [pencilDet_mul_relation _ _ _ (X_sub_C_ne_zero x) hF,
    pencilDet_eq_rootEval _ _ (X_sub_C_ne_zero x) (Splits.X_sub_C x)]
  simp [rootEval]
end DotFaltReciprocity
end

-- FaltGoodPrimeGaussExtract
section
open Polynomial
open scoped Padic
namespace DotFaltReciprocity
theorem monic_pencilDet_eq_norm {K : Type*} [Field K] (r s : K[X]) (hr : r.Monic) :
    pencilDet r s=Algebra.norm K (AdjoinRoot.mk r s) := by
  unfold pencilDet monicPencilRelation
  rw [hr.leadingCoeff,inv_one,map_one,mul_one]
theorem norm_split_monic_test_factor {R : Type*} [CommRing R] [IsDomain R]
    (x : R) (r s : R[X]) (hr : r.Monic) :
    Algebra.norm R (AdjoinRoot.mk ((X-C x)*r) s) = s.eval x * Algebra.norm R (AdjoinRoot.mk r s) := by
  let K := FractionRing R
  let e : R →+* K := algebraMap R K
  apply IsFractionRing.injective R K
  rw [map_mul,map_norm_mk_ring e _ _ ((monic_X_sub_C x).mul hr),map_norm_mk_ring e _ _ hr]
  have hM : (((X-C x)*r).map e).Monic := ((monic_X_sub_C x).mul hr).map e
  rw [←monic_pencilDet_eq_norm _ _ hM,←monic_pencilDet_eq_norm _ _ (hr.map e),
    Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
    pencilDet_split_test_point _ _ _ (hr.map e).ne_zero]
  have he : (s.map e).eval (e x)=e (s.eval x) := by
    rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
  rw [he]
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_gauss_const_mul (a : ℤ_[p]) (r : (ℤ_[p])[X]) :
    (C a*r).gaussNorm (normRingSeminorm ℤ_[p]) 1 =
      ‖a‖*r.gaussNorm (normRingSeminorm ℤ_[p]) 1 := by
  let ν := normRingSeminorm ℤ_[p]
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm ν 1 (C a*r)
  obtain ⟨j,hj⟩ := exists_eq_gaussNorm ν 1 r
  have hc (n : ℕ) : ν ((C a*r).coeff n)=‖a‖*ν (r.coeff n) := by
    rw [coeff_C_mul]
    change ‖a*r.coeff n‖=‖a‖*‖r.coeff n‖
    exact norm_mul a (r.coeff n)
  apply le_antisymm
  · rw [hi,one_pow,mul_one,hc]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [one_pow,mul_one] using le_gaussNorm ν r (show (0:ℝ)≤1 by norm_num) i) (norm_nonneg _)
  · rw [hj,one_pow,mul_one,←hc]
    simpa only [one_pow,mul_one] using le_gaussNorm ν (C a*r) (show (0:ℝ)≤1 by norm_num) j
theorem gauss_norm_extract_actual_test {k : Type*} [Field k] (red : ℤ_[p] →+* k)
    (hker : RingHom.ker red=IsLocalRing.maximalIdeal ℤ_[p])
    (x : (ℤ_[p])[X]) (r s : ((ℤ_[p])[X])[X]) (hr : r.Monic) (a : ℤ_[p])
    (ha : s.eval x=C a)
    (hn : (Algebra.norm ((ℤ_[p])[X]) (AdjoinRoot.mk r s)).map red≠0) :
    (Algebra.norm ((ℤ_[p])[X]) (AdjoinRoot.mk ((X-C x)*r) s)).gaussNorm (normRingSeminorm ℤ_[p]) 1=‖a‖ := by
  rw [norm_split_monic_test_factor x r s hr,ha,padic_gauss_const_mul,
    gauss_one_of_residue_polynomial_ne_zero red hker _ hn,mul_one]
end DotFaltReciprocity
end

-- FaltReciprocalPencilResidual
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [Field K] [Infinite K]
theorem exists_reciprocal_pencil_residual_avoiding
    (n : ℕ) (hn : 2 < n) (c x y : K) (hc : c ≠ 0)
    (S : Finset (K × K)) (hS : (x,y) ∉ S)
    (hxy : y^2 = (X+C c*X^n : K[X]).eval x)
    (hs : (2:K)*y ≠ 0 ∨ (X+C c*X^n : K[X]).derivative.eval x ≠ 0) :
    ∃ t : K, ∃ r : K[X],
      let q : K[X] := C y+C t*(X-C x)
      (∀ p ∈ S, q.eval p.1 ≠ p.2) ∧
      C c⁻¹*((X+C c*X^n)-q^2)=(X-C x)*r ∧
      r.Monic ∧ r.natDegree=n-1 ∧ r.eval x ≠ 0 := by
  let F : K[X] := X+C c*X^n
  obtain ⟨t,ht,hder⟩ := exists_pencil_avoiding F x y S hS hs
  let q : K[X] := C y+C t*(X-C x)
  let G : K[X] := C c⁻¹*(F-q^2)
  let L : K[X] := C c⁻¹*(X-q^2)
  have hi : (C c⁻¹ : K[X])*C c=1 := by
    rw [←map_mul,inv_mul_cancel₀ hc,map_one]
  have hform : G=X^n+L := by
    calc
      G = ((C c⁻¹)*C c)*X^n + L := by dsimp [G,F,L]; ring
      _ = _ := by rw [hi,one_mul]
  have hqd : q.natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
  have hq2 : (q^2).natDegree ≤ 2 := by
    simpa using (natDegree_pow_le_of_le 2 hqd)
  have hL : L.natDegree < n := by
    apply (natDegree_C_mul_le _ _).trans_lt
    apply (natDegree_sub_le _ _).trans_lt
    exact max_lt (natDegree_X_le.trans_lt (by omega)) (hq2.trans_lt hn)
  have hmon : G.Monic := by
    rw [hform]
    exact monic_X_pow_add (degree_le_natDegree.trans_lt (by exact_mod_cast hL))
  have hdeg : G.natDegree=n := by
    rw [hform,natDegree_add_eq_left_of_natDegree_lt (by simpa only [natDegree_X_pow] using hL),natDegree_X_pow]
  have hroot : IsRoot G x := by
    simp [IsRoot,G,q,show F.eval x=y^2 from hxy.symm]
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr hroot
  have hrm : r.Monic := (monic_X_sub_C x).of_mul_monic_left (hr ▸ hmon)
  have hrd : r.natDegree=n-1 := by
    rw [hr,(monic_X_sub_C x).natDegree_mul hrm,natDegree_X_sub_C] at hdeg
    omega
  have hnz : G.derivative.eval x ≠ 0 := by
    have he : G = C (-c⁻¹)*(q^2-F) := by dsimp [G]; rw [map_neg]; ring
    rw [he,derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc)) hder
  refine ⟨t,r,ht,hr,hrm,hrd,?_⟩
  intro hz
  apply hnz
  rw [hr,derivative_mul]
  simp [hz]
end DotFaltIncidence
end

-- FaltReciprocalPencilResidualDet
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [Field K] [IsAlgClosed K]
theorem exists_reciprocal_pencil_nonzero_residual_det (n : ℕ) (hn : 2 < n)
    (x y c : K) (hc0 : c≠0) (a b : K[X])
    (hc : y^2=(X+C c*X^n : K[X]).eval x)
    (hs : (2:K)*y ≠ 0 ∨ (X+C c*X^n : K[X]).derivative.eval x ≠ 0)
    (hnorm : a^2-b^2*(X+C c*X^n) ≠ 0) :
    ∃ t : K, ∃ r : K[X],
      let q : K[X] := C y+C t*(X-C x)
      C c⁻¹*((X+C c*X^n)-q^2)=(X-C x)*r ∧
      r.Monic ∧ r.natDegree=n-1 ∧ r.eval x ≠ 0 ∧
      Algebra.norm K (AdjoinRoot.mk r (a+b*q)) ≠ 0 := by
  classical
  let f : K[X] := X+C c*X^n
  let S₀ : Finset (K × K) := (a^2-b^2*f).roots.toFinset.biUnion fun z =>
    ((X^2-C (f.eval z) : K[X]).roots.toFinset.image fun w => (z,w))
  let S := S₀.erase (x,y)
  have hS : (x,y) ∉ S := Finset.notMem_erase _ _
  obtain ⟨t,r,havoid,hr,hm,hd,hrx⟩ :=
    exists_reciprocal_pencil_residual_avoiding n hn c x y hc0 S hS hc hs
  let q : K[X] := C y+C t*(X-C x)
  refine ⟨t,r,hr,hm,hd,hrx,residual_det_ne_zero r (a+b*q) hm (IsAlgClosed.splits _) ?_⟩
  intro z hz hbad
  have hzx : z ≠ x := fun he => hrx (he ▸ hz)
  have hyz : (q.eval z)^2 = f.eval z := by
    have hv := congrArg (fun u : K[X] => u.eval z) hr
    change (C c⁻¹*(f-q^2)).eval z = ((X-C x)*r).eval z at hv
    simp only [eval_mul,eval_C,eval_sub,eval_pow,eval_X,hz,mul_zero] at hv
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (inv_ne_zero hc0))).symm
  have hz0 : a.eval z + b.eval z*q.eval z = 0 := by
    simpa only [eval_add,eval_mul] using hbad
  have hza : a.eval z = -(b.eval z*q.eval z) := eq_neg_of_add_eq_zero_left hz0
  have hzr : (a^2-b^2*f).eval z = 0 := by
    rw [eval_sub,eval_mul,eval_pow,eval_pow,hza,←hyz]
    ring
  have hquad : (X^2-C (f.eval z) : K[X]) ≠ 0 := by
    intro he
    have hh := congrArg (fun p : K[X] => p.coeff 2) he
    simpa using hh
  have hp₀ : (z,q.eval z) ∈ S₀ := by
    refine Finset.mem_biUnion.mpr ⟨z, Multiset.mem_toFinset.mpr
      ((mem_roots hnorm).mpr hzr), Finset.mem_image.mpr ⟨q.eval z, ?_, rfl⟩⟩
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hquad).mpr
    simp [eval_sub,eval_pow,hyz]
  have hp : (z,q.eval z) ∈ S :=
    Finset.mem_erase.mpr ⟨fun he => hzx (congrArg Prod.fst he), hp₀⟩
  exact (havoid _ hp) rfl
end DotFaltIncidence
end

-- FaltReciprocalSectionNormNonzero
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [Field K]
theorem reciprocal_section_norm_ne_zero
    (n : ℕ) (hn : 1<n) (c : K) (a b : K[X]) (hab : a≠0 ∨ b≠0) :
    a^2-b^2*(X+C c*X^n)≠0 := by
  let F : K[X] := X+C c*X^n
  let G : K[X] := 1+C c*X^(n-1)
  have hf : F=X*G := by
    change X+C c*X^n = X*(1+C c*X^(n-1))
    have hp : X^n=(X:K[X])^(n-1)*X := by
      nth_rw 1 [show n=n-1+1 by omega]
      rw [pow_succ]
    rw [hp]
    ring
  have hGn : ¬ IsRoot G (0:K) := by
    rw [IsRoot]
    simp [G,zero_pow (show n-1≠0 by omega)]
  have hG : G≠0 := by
    intro h0
    apply hGn
    simp [h0,IsRoot]
  have hF : F≠0 := by rw [hf]; exact mul_ne_zero X_ne_zero hG
  have hmX : rootMultiplicity (0:K) (X:K[X])=1 := by
    simpa only [map_zero,sub_zero] using (rootMultiplicity_X_sub_C_self (x:=(0:K)))
  have hmF : rootMultiplicity (0:K) F=1 := by
    rw [hf,rootMultiplicity_mul (mul_ne_zero X_ne_zero hG),hmX,rootMultiplicity_eq_zero hGn,add_zero]
  intro hz
  change a^2-b^2*F=0 at hz
  have he := sub_eq_zero.mp hz
  by_cases hB : b=0
  · have hA := hab.resolve_right (not_not_intro hB)
    apply pow_ne_zero 2 hA
    simpa [hB] using he
  · have hA : a≠0 := by
      intro ha
      have hbF := mul_ne_zero (pow_ne_zero 2 hB) hF
      rw [ha,zero_pow (by decide)] at he
      exact hbF he.symm
    have hh := congrArg (rootMultiplicity (0:K)) he
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 hB) hF),hmF,
      pow_two a,pow_two b,rootMultiplicity_mul (mul_ne_zero hA hA),
      rootMultiplicity_mul (mul_ne_zero hB hB)] at hh
    omega
end DotFaltIncidence
end

-- FaltUniversalReciprocalPrimitive
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity
variable {R : Type*} [CommRing R] [Nontrivial R]
theorem reciprocal_pencil_residual_ring (n : ℕ) (hn : 2<n) (x y t c k : R) (hk : k*c=1)
    (hc : y^2=(X+C c*X^n : R[X]).eval x) :
    let q : R[X] := C y+C t*(X-C x)
    ∃ r : R[X], C k*((X+C c*X^n)-q^2)=(X-C x)*r ∧ r.Monic := by
  intro q
  let F : R[X] := X+C c*X^n
  let G : R[X] := C k*(F-q^2)
  let L : R[X] := C k*(X-q^2)
  have hi : (C k : R[X])*C c=1 := by rw [←map_mul,hk,map_one]
  have hform : G=X^n+L := by
    calc
      G = ((C k)*C c)*X^n + L := by dsimp [G,F,L]; ring
      _ = _ := by rw [hi,one_mul]
  have hqd : q.natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
  have hq2 : (q^2).natDegree ≤ 2 := by simpa using (natDegree_pow_le_of_le 2 hqd)
  have hL : L.natDegree < n := by
    apply (natDegree_C_mul_le _ _).trans_lt
    apply (natDegree_sub_le _ _).trans_lt
    exact max_lt (natDegree_X_le.trans_lt (by omega)) (hq2.trans_lt hn)
  have hmon : G.Monic := by
    rw [hform]
    exact monic_X_pow_add (degree_le_natDegree.trans_lt (by exact_mod_cast hL))
  have hroot : IsRoot G x := by simp [IsRoot,G,q,show F.eval x=y^2 from hc.symm]
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr hroot
  exact ⟨r,hr,(monic_X_sub_C x).of_mul_monic_left (hr ▸ hmon)⟩
theorem reciprocal_universal_residue_determinant {k E : Type*} [Field k] [Field E] [IsAlgClosed E]
    (red : R →+* k) (emb : k →+* E)
    (n : ℕ) (hn : 2<n) (x y c b₀ : R) (hInv : b₀*c=1) (a b : R[X])
    (hc : y^2=(X+C c*X^n : R[X]).eval x)
    (hs : let f : E[X] := X+C (emb (red c))*X^n
      (2:E)*emb (red y)≠0 ∨ f.derivative.eval (emb (red x))≠0)
    (hsec : a.map (emb.comp red)≠0 ∨ b.map (emb.comp red)≠0) :
    let q : (R[X])[X] := C (C y)+C (X:R[X])*(X-C (C x))
    ∃ r : (R[X])[X],
      C (C b₀)*((X+C (C c)*X^n)-q^2)=(X-C (C x))*r ∧ r.Monic ∧
        (Algebra.norm (R[X]) (AdjoinRoot.mk r (a.map C+b.map C*q))).map red≠0 := by
  intro q
  have hi : (C b₀:R[X])*C c=1 := by rw [←map_mul,hInv,map_one]
  have hcr : (C y:R[X])^2=(X+C (C c)*X^n : (R[X])[X]).eval (C x) := by
    simpa only [eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow] using
      congrArg (C : R →+* R[X]) hc
  obtain ⟨r,hr,hrm⟩ := reciprocal_pencil_residual_ring n hn (C x) (C y) (X:R[X]) (C c) (C b₀) hi hcr
  refine ⟨r,hr,hrm,?_⟩
  let e := emb.comp red
  have hinv : e b₀*e c=1 := by rw [←map_mul,hInv,map_one]
  have hcn : e c≠0 := by intro h; rw [h,mul_zero] at hinv; exact zero_ne_one hinv
  have hce : (e y)^2=(X+C (e c)*X^n : E[X]).eval (e x) := by
    simpa only [eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow] using congrArg e hc
  have hk : e b₀=(e c)⁻¹ := by
    calc
      e b₀ = (e b₀*e c)*(e c)⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hcn,mul_one]
      _ = _ := by rw [hinv,one_mul]
  have hnorm := reciprocal_section_norm_ne_zero n (by omega) (e c) (a.map e) (b.map e) hsec
  obtain ⟨t,F,hF,_,_,_,hD⟩ :=
    exists_reciprocal_pencil_nonzero_residual_det n hn (e x) (e y) (e c) hcn (a.map e) (b.map e) hce hs hnorm
  apply determinant_residue_polynomial_ne_zero_of_specialization red emb t r _ hrm
  let ev := (eval₂RingHom emb t).comp (mapRingHom red)
  have evC (s : R) : ev (C s)=e s := by simp [ev,e,eval₂_C]
  have evX : ev (X:R[X])=t := by simp [ev,eval₂_X]
  have hq : q.map ev=C (e y)+C t*(X-C (e x)) := by
    simp only [q,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
      Polynomial.map_X,Polynomial.map_C,evC,evX]
  have hrr : r.map ev=F := by
    have hh := congrArg (Polynomial.map ev) hr
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
      Polynomial.map_X,Polynomial.map_C,Polynomial.map_pow,evC] at hh
    rw [evX,hk,hF] at hh
    exact mul_left_cancel₀ (X_sub_C_ne_zero (e x)) hh.symm
  have hcompose : ev.comp C=e := RingHom.ext evC
  change Algebra.norm E (AdjoinRoot.mk (r.map ev) ((a.map C+b.map C*q).map ev))≠0
  rw [hrr,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_map,hcompose,hq]
  exact hD
end DotFaltIncidence
end

-- FaltGoodResidueSmooth
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [Field K]
theorem affine_pencil_smooth_residue (g : ℕ) (c x y : K)
    (hc : c≠0) (h2 : (2:K)≠0) (hd : ((2*g+1:ℕ):K)≠0)
    (hy : y^2=(X^(2*g+1)+C c : K[X]).eval x) :
    (2:K)*y≠0 ∨ (X^(2*g+1)+C c : K[X]).derivative.eval x≠0 := by
  by_cases hy₀ : y≠0
  · exact Or.inl (mul_ne_zero h2 hy₀)
  · right
    push_neg at hy₀
    have hx : x≠0 := by
      intro hx₀
      rw [hy₀,zero_pow (by decide),eval_add,eval_pow,eval_X,eval_C,hx₀,zero_pow (by omega),zero_add] at hy
      exact hc hy.symm
    rw [derivative_add,derivative_X_pow,derivative_C,add_zero,eval_mul,eval_C,eval_pow,eval_X]
    exact mul_ne_zero hd (pow_ne_zero _ hx)
theorem reciprocal_pencil_smooth_residue (g : ℕ) (c x y : K)
    (h2 : (2:K)≠0) (hd : ((2*g+1:ℕ):K)≠0)
    (hy : y^2=(X+C c*X^(2*g+2) : K[X]).eval x) :
    (2:K)*y≠0 ∨ (X+C c*X^(2*g+2) : K[X]).derivative.eval x≠0 := by
  by_cases hy₀ : y≠0
  · exact Or.inl (mul_ne_zero h2 hy₀)
  · right
    rw [derivative_add,derivative_X,derivative_mul,derivative_C,zero_mul,zero_add,derivative_X_pow,
      eval_add,eval_one,eval_mul,eval_C,eval_mul,eval_C,eval_pow,eval_X]
    have he : 2*g+2-1=2*g+1 := by omega
    rw [he]
    by_cases hx : x=0
    · rw [hx,zero_pow (by omega),mul_zero,mul_zero,add_zero]; exact one_ne_zero
    · push_neg at hy₀
      rw [hy₀,zero_pow (by decide),eval_add,eval_mul,eval_C,eval_pow,eval_X,
        pow_succ x (2*g+1)] at hy
      have he : x*(1+c*x^(2*g+1))=0 := by linear_combination -hy
      have h := (mul_eq_zero.mp he).resolve_left hx
      have hcx : c*x^(2*g+1)=-1 := by linear_combination h
      have hn : ((2*g+2:ℕ):K)=((2*g+1:ℕ):K)+1 := by push_cast; ring
      rw [show c*(((2*g+2:ℕ):K)*x^(2*g+1))=((2*g+2:ℕ):K)*(c*x^(2*g+1)) by ring,hn]
      rw [hcx]
      convert neg_ne_zero.mpr hd using 1 <;> ring
theorem affine_section_norm_ne_zero (g : ℕ) (c : K) (a b : K[X]) (hab : a≠0 ∨ b≠0) :
    a^2-b^2*(X^(2*g+1)+C c)≠0 := by
  intro hz
  obtain he := sub_eq_zero.mp hz
  by_cases hb : b=0
  · exact pow_ne_zero 2 (hab.resolve_right (not_not_intro hb)) (by simpa [hb] using he)
  · have hF : (X^(2*g+1)+C c : K[X]).Monic := monic_X_pow_add_C c (by omega)
    have ha : a≠0 := by
      intro ha₀
      rw [ha₀,zero_pow (by decide)] at he
      exact (mul_ne_zero (pow_ne_zero 2 hb) hF.ne_zero) he.symm
    have hh := congrArg Polynomial.natDegree he
    rw [natDegree_mul (pow_ne_zero 2 hb) hF.ne_zero,natDegree_pow,natDegree_pow,natDegree_X_pow_add_C] at hh
    omega
end DotFaltIncidence
end

-- FaltGoodPrincipalPencilGauss
section
open Polynomial
open scoped Padic
namespace DotFaltIncidence
open DotFaltReciprocity
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem good_affine_principal_pencil_gauss
    {k E : Type*} [Field k] [Field E] [IsAlgClosed E]
    (red : ℤ_[p] →+* k) (emb : k →+* E)
    (hker : RingHom.ker red=IsLocalRing.maximalIdeal ℤ_[p])
    (g : ℕ) (hg : 0<g) (x y c : ℤ_[p]) (a b : (ℤ_[p])[X])
    (hc : y^2=(X^(2*g+1)+C c : (ℤ_[p])[X]).eval x)
    (hc0 : emb (red c)≠0) (h2 : (2:E)≠0) (hd : ((2*g+1:ℕ):E)≠0)
    (hsec : a.map (emb.comp red)≠0 ∨ b.map (emb.comp red)≠0) :
    let q : ((ℤ_[p])[X])[X] := C (C y)+(X-C (C x))*(X^g+C (X:(ℤ_[p])[X]))
    let s := a.map C+b.map C*q
    (Algebra.norm ((ℤ_[p])[X])
      (AdjoinRoot.mk (q^2-(X^(2*g+1)+C (C c))) s)).gaussNorm (normRingSeminorm ℤ_[p]) 1 =
      ‖a.eval x+b.eval x*y‖ := by
  intro q s
  let e := emb.comp red
  have hce : (e y)^2=(X^(2*g+1)+C (e c) : E[X]).eval (e x) := by
    simpa only [eval_add,eval_pow,eval_X,eval_C,map_add,map_pow] using congrArg e hc
  have hsm := affine_pencil_smooth_residue g (e c) (e x) (e y) hc0 h2 hd hce
  have hnorm := affine_section_norm_ne_zero g (e c) (a.map e) (b.map e) hsec
  obtain ⟨r,hr,hrm,hprim⟩ := affine_universal_residue_determinant red emb g hg x y c a b hc hsm hnorm
  change q^2-(X^(2*g+1)+C (C c))=_ at hr
  have hs (f : (ℤ_[p])[X]) : (f.map C).eval (C x)=C (f.eval x) := by
    rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
  have htest : s.eval (C x)=C (a.eval x+b.eval x*y) := by
    have hq : q.eval (C x)=C y := by simp [q]
    simp only [s,eval_add,eval_mul,hs,hq,map_add,map_mul]
  rw [hr]
  exact gauss_norm_extract_actual_test red hker (C x) r s hrm _ htest hprim
theorem good_reciprocal_principal_pencil_gauss
    {k E : Type*} [Field k] [Field E] [IsAlgClosed E]
    (red : ℤ_[p] →+* k) (emb : k →+* E)
    (hker : RingHom.ker red=IsLocalRing.maximalIdeal ℤ_[p])
    (g : ℕ) (hg : 0<g) (x y c cI : ℤ_[p]) (hI : cI*c=1) (a b : (ℤ_[p])[X])
    (hc : y^2=(X+C c*X^(2*g+2) : (ℤ_[p])[X]).eval x)
    (h2 : (2:E)≠0) (hd : ((2*g+1:ℕ):E)≠0)
    (hsec : a.map (emb.comp red)≠0 ∨ b.map (emb.comp red)≠0) :
    let q : ((ℤ_[p])[X])[X] := C (C y)+C (X:(ℤ_[p])[X])*(X-C (C x))
    let s := a.map C+b.map C*q
    (Algebra.norm ((ℤ_[p])[X])
      (AdjoinRoot.mk (C (C cI)*((X+C (C c)*X^(2*g+2))-q^2)) s)).gaussNorm (normRingSeminorm ℤ_[p]) 1 =
      ‖a.eval x+b.eval x*y‖ := by
  intro q s
  let e := emb.comp red
  have hce : (e y)^2=(X+C (e c)*X^(2*g+2) : E[X]).eval (e x) := by
    simpa only [eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow] using congrArg e hc
  have hsm := reciprocal_pencil_smooth_residue g (e c) (e x) (e y) h2 hd hce
  obtain ⟨r,hr,hrm,hprim⟩ := reciprocal_universal_residue_determinant red emb (2*g+2) (by omega)
    x y c cI hI a b hc hsm hsec
  change C (C cI)*((X+C (C c)*X^(2*g+2))-q^2)=_ at hr
  have hs (f : (ℤ_[p])[X]) : (f.map C).eval (C x)=C (f.eval x) := by
    rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
  have htest : s.eval (C x)=C (a.eval x+b.eval x*y) := by
    have hq : q.eval (C x)=C y := by simp [q]
    simp only [s,eval_add,eval_mul,hs,hq,map_add,map_mul]
  rw [hr]
  exact gauss_norm_extract_actual_test red hker (C x) r s hrm _ htest hprim
end DotFaltIncidence
end

-- FaltReciprocalLineAffineBridge
section
open Polynomial
namespace DotFaltIncidence
theorem reciprocal_line_affine_evaluation {K : Type*} [Field K]
    (g : ℕ) (u₀ v₀ t u x : K) (h : u*x=1) :
    let Q : K[X] := C (v₀-t*u₀)*X^(g+1)+C t*X^g
    Q.eval x*u^(g+1)=v₀+t*(u-u₀) := by
  intro Q
  have h' : x*u=1 := (mul_comm _ _).trans h
  have hp : x^g*u^(g+1)=u := by rw [pow_succ u g,←mul_assoc,←mul_pow,h',one_pow,one_mul]
  have hq : x^(g+1)*u^(g+1)=1 := by rw [←mul_pow,h',one_pow]
  simp only [Q,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  rw [add_mul,mul_assoc (v₀-t*u₀),hq,mul_one,mul_assoc t,hp]
  ring
theorem reciprocal_line_affine_nondegenerate {K : Type*} [Field K]
    (g : ℕ) (u₀ v₀ : K) (hu : u₀≠0) :
    let leading : K[X] := C v₀ - C u₀*X
    leading≠0 ∧ leading.natDegree=1 := by
  intro leading
  have ht : leading.coeff 1=-u₀ := by simp [leading,coeff_sub,coeff_C_mul]
  have hne : leading.coeff 1≠0 := by rw [ht]; exact neg_ne_zero.mpr hu
  have hd : leading.natDegree≤1 := (natDegree_sub_le _ _).trans (max_le
    (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  exact ⟨by intro h; simp [h] at hne, le_antisymm hd (le_natDegree_of_ne_zero hne)⟩
end DotFaltIncidence
end

-- FaltReciprocalRootMultiset
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [Field K]
noncomputable def linearProduct (S : Multiset K) : K[X] :=
  (S.map fun a => X-C a).prod
theorem linearProduct_monic_degree (S : Multiset K) :
    (linearProduct S).Monic ∧ (linearProduct S).natDegree=S.card := by
  induction S using Multiset.induction_on with
  | empty => simp [linearProduct]
  | cons a S ih =>
    have h : linearProduct (a ::ₘ S)=(X-C a)*linearProduct S := by
      simp only [linearProduct,Multiset.map_cons,Multiset.prod_cons]
    rw [h]
    refine ⟨(monic_X_sub_C a).mul ih.1,?_⟩
    rw [(monic_X_sub_C a).natDegree_mul ih.1,natDegree_X_sub_C,ih.2,Multiset.card_cons,Nat.add_comm]
theorem linearProduct_roots (S : Multiset K) : (linearProduct S).roots=S := by
  induction S using Multiset.induction_on with
  | empty => simp [linearProduct]
  | cons a S ih =>
    have h : linearProduct (a ::ₘ S)=(X-C a)*linearProduct S := by
      simp only [linearProduct,Multiset.map_cons,Multiset.prod_cons]
    rw [h,roots_mul (mul_ne_zero (X_sub_C_ne_zero a) (linearProduct_monic_degree S).1.ne_zero),
      roots_X_sub_C,ih,Multiset.singleton_add]
theorem reflect_linearProduct (S : Multiset K) (hS : ∀ a ∈ S,a≠0) :
    (linearProduct S).reflect S.card =
      C (S.map Neg.neg).prod * linearProduct (S.map Inv.inv) := by
  induction S using Multiset.induction_on with
  | empty =>
    simp only [linearProduct,Multiset.map_zero,Multiset.prod_zero,Multiset.card_zero,map_one,mul_one]
    simpa only [map_one,pow_zero,mul_one] using (reflect_C (1:K) 0)
  | cons a S ih =>
    have ha : a≠0 := hS a (Multiset.mem_cons_self _ _)
    have hT : ∀ t ∈ S,t≠0 := fun t ht => hS t (Multiset.mem_cons_of_mem ht)
    have haa : ((X-C a : K[X]).reflect 1)=C (-a)*(X-C a⁻¹) := by
      rw [reflect_sub,show (X:K[X])=(X:K[X])^1 from (pow_one _).symm,reflect_monomial,
        revAt_le le_rfl,Nat.sub_self,pow_zero,reflect_C,pow_one,mul_sub,←map_mul,
        neg_mul, mul_inv_cancel₀ ha]
      simp only [map_neg,map_one]
      ring
    have h (a : K) (S : Multiset K) :
        linearProduct (a ::ₘ S)=(X-C a)*linearProduct S := by
      simp only [linearProduct,Multiset.map_cons,Multiset.prod_cons]
    rw [h,Multiset.card_cons,show S.card+1=1+S.card by omega,
      reflect_mul _ _ (by rw [natDegree_X_sub_C]) (linearProduct_monic_degree S).2.le,
      haa,ih hT,Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,h,map_mul]
    ring
theorem reflect_split_roots_inverse (P : K[X]) (hne : P≠0) (hs : P.Splits)
    (h0 : P.eval 0≠0) :
    (P.reflect P.natDegree).roots=P.roots.map Inv.inv := by
  have hS : ∀ a ∈ P.roots,a≠0 := by
    intro a ha he
    rw [he] at ha
    exact h0 ((mem_roots hne).mp ha)
  let lc := P.leadingCoeff
  have hF : P=C lc*linearProduct P.roots := hs.eq_prod_roots
  have hh : P.reflect P.natDegree = C lc*(linearProduct P.roots).reflect P.roots.card := by
    conv_lhs => rw [hs.natDegree_eq_card_roots]
    rw [←reflect_C_mul,←hF]
  have hnS (S : Multiset K) (hS : ∀ a ∈ S,a≠0) : (S.map Neg.neg).prod≠0 := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a S ih =>
      rw [Multiset.map_cons,Multiset.prod_cons]
      exact mul_ne_zero (neg_ne_zero.mpr (hS a (Multiset.mem_cons_self _ _)))
        (ih fun t ht => hS t (Multiset.mem_cons_of_mem ht))
  have hc := hnS P.roots hS
  rw [hh,reflect_linearProduct _ hS,roots_C_mul _ (leadingCoeff_ne_zero.mpr hne),roots_C_mul _ hc,
    linearProduct_roots]
end DotFaltIncidence
end

-- FaltReciprocalLineReflect
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [Field K]
theorem high_reciprocal_line_reflect (g : ℕ) (c α t : K) :
    let Q : K[X] := C α*X^(g+1)+C t*X^g
    let F : K[X] := Q^2-(X^(2*g+1)+C c)
    F.reflect (2*g+2)=(C α+C t*X)^2-(X+C c*X^(2*g+2)) := by
  intro Q F
  have hqD : Q.natDegree≤g+1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_C_mul_X_pow_le _ _) ((natDegree_C_mul_X_pow_le _ _).trans (by omega))
  have hrevQ : Q.reflect (g+1)=C α+C t*X := by
    have h₁ : revAt (g+1) (g+1)=0 := by rw [revAt_le le_rfl,Nat.sub_self]
    have h₂ : revAt (g+1) g=1 := by rw [revAt_le (by omega)]; omega
    simp only [Q,reflect_add,reflect_C_mul_X_pow,h₁,h₂,pow_zero,pow_one,mul_one]
  have hrevF :
      (X^(2*g+1)+C c : K[X]).reflect (2*g+2)=X+C c*X^(2*g+2) := by
    have h₁ : revAt (2*g+2) (2*g+1)=1 := by rw [revAt_le (by omega)]; omega
    simp only [reflect_add,reflect_monomial,h₁,pow_one,reflect_C]
  have hsub (A B : K[X]) (n : ℕ) :
      (A-B).reflect n=A.reflect n-B.reflect n := by ext i; simp only [coeff_reflect,coeff_sub]
  change (Q^2-(X^(2*g+1)+C c)).reflect (2*g+2)=_
  rw [hsub,hrevF,pow_two,show 2*g+2=(g+1)+(g+1) by omega,
    reflect_mul Q Q hqD hqD,hrevQ,pow_two]
end DotFaltIncidence
end

-- FaltWeightedReciprocalRoots
section
open Polynomial
namespace DotFaltReciprocity
open DotFaltIncidence
variable {K : Type*} [Field K]
theorem rootEval_reciprocal_weighted (F G W H : K[X]) (k : ℕ)
    (hG : G.roots=F.roots.map Inv.inv)
    (h : ∀ x ∈ F.roots, H.eval x⁻¹*x^k=W.eval x) :
    rootEval G H*(rootEval F X)^k = rootEval F W := by
  unfold rootEval
  rw [hG,Multiset.map_map]
  simp only [Polynomial.eval_X]
  rw [←Multiset.prod_map_pow,←Multiset.prod_map_mul]
  congr 1
  exact Multiset.map_congr rfl (fun x hx => h x hx)
theorem even_degree_root_product (F : K[X]) (hF : F≠0) (hs : F.Splits) (t : ℕ)
    (he : F.natDegree=2*t) :
    rootEval F X = F.eval 0 / F.leadingCoeff := by
  have hn : F.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr hF
  have h := hs.eval_eq_prod_roots 0
  change F.eval 0=F.leadingCoeff*(F.roots.map fun z => 0-z).prod at h
  simp only [zero_sub] at h
  have hneg (S : Multiset K) : (S.map Neg.neg).prod = (-1:K)^S.card*S.prod := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a S ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.card_cons,pow_succ,Multiset.prod_cons]
      ring
  change F.eval 0=F.leadingCoeff*(F.roots.map Neg.neg).prod at h
  rw [hneg,←hs.natDegree_eq_card_roots,he,pow_mul,neg_one_sq,one_pow,one_mul] at h
  have heval : rootEval F X=F.roots.prod := by simp [rootEval]
  rw [heval]
  exact (eq_div_iff hn).2 (by rw [mul_comm,h])
end DotFaltReciprocity
end

-- FaltReciprocalPencilNormTransfer
section
open Polynomial
namespace DotFaltReciprocity
open DotFaltIncidence
variable {K : Type*} [Field K]
theorem reciprocal_pencil_norm_transfer (g k : ℕ) (hg : 0<g) (hk : g+1≤k)
    (c α t : K) (hc : c≠0) (hα : α≠0) (A B : K[X])
    (hA : A.natDegree≤k) (hB : B.natDegree≤k-(g+1))
    (hs : ((C α*X^(g+1)+C t*X^g)^2-(X^(2*g+1)+C c) : K[X]).Splits)
    (hs' : (C (-c⁻¹)*(((C α*X^(g+1)+C t*X^g)^2-(X^(2*g+1)+C c) : K[X]).reflect (2*g+2))).Splits) :
    let q : K[X] := C α*X^(g+1)+C t*X^g
    let F := q^2-(X^(2*g+1)+C c)
    let G := C (-c⁻¹)*(F.reflect (2*g+2))
    let H := A.reflect k+(B.reflect (k-(g+1)))*(C α+C t*X)
    α^(2*k)*pencilDet F (A+B*q)=(-c)^k*pencilDet G H := by
  intro q F G H
  have hHi : (C α*X^(g+1) : K[X]).natDegree=g+1 := natDegree_C_mul_X_pow _ _ hα
  have hlo : (C t*X^g : K[X]).natDegree<(C α*X^(g+1) : K[X]).natDegree :=
    by rw [hHi]; exact (natDegree_C_mul_X_pow_le _ _).trans_lt (Nat.lt_succ_self _)
  have hqD : q.natDegree=g+1 := (natDegree_add_eq_left_of_natDegree_lt hlo).trans hHi
  have hqC : q.leadingCoeff=α := by
    change (C α*X^(g+1)+C t*X^g : K[X]).leadingCoeff=α
    rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hlo),leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]
  have hdeg : (X^(2*g+1)+C c : K[X]).natDegree < (q^2).natDegree := by
    rw [natDegree_X_pow_add_C,natDegree_pow,hqD]; omega
  have hFD : F.natDegree=2*g+2 := by
    change (q^2-(X^(2*g+1)+C c)).natDegree=_
    rw [natDegree_sub_eq_left_of_natDegree_lt hdeg,natDegree_pow,hqD]
    omega
  have hFC : F.leadingCoeff=α^2 := by
    change (q^2-(X^(2*g+1)+C c)).leadingCoeff=_
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hdeg),leadingCoeff_pow,hqC]
  have h0 : F.eval 0=-c := by
    simp [F,q,zero_pow (show g≠0 by omega),zero_pow (show g+1≠0 by omega),
      zero_pow (show 2*g+1≠0 by omega)]
  have h0n : F.eval 0≠0 := by rw [h0]; exact neg_ne_zero.mpr hc
  have hFn : F≠0 := fun h => h0n (by rw [h,eval_zero])
  have hGn : G≠0 := mul_ne_zero
    (C_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero hc)))
    (by rw [ne_eq,reflect_eq_zero_iff]; exact hFn)
  have hr : G.roots=F.roots.map Inv.inv := by
    change (C (-c⁻¹)*(F.reflect (2*g+2))).roots=_
    rw [roots_C_mul _ (neg_ne_zero.mpr (inv_ne_zero hc)),←hFD]
    exact reflect_split_roots_inverse F hFn hs h0n
  have hval (x : K) (hx : x∈F.roots) : H.eval x⁻¹*x^k=(A+B*q).eval x := by
    have hx0 : x≠0 := by intro h; rw [h] at hx; exact h0n ((mem_roots hFn).mp hx)
    have hpow (l : ℕ) : x^l*(x⁻¹)^l=1 := by rw [←mul_pow,mul_inv_cancel₀ hx0,one_pow]
    have hq : q.eval x*(x⁻¹)^(g+1)=α+t*x⁻¹ := by
      have hp : x^g*(x⁻¹)^(g+1)=x⁻¹ := by rw [pow_succ (x⁻¹) g,←mul_assoc,hpow,one_mul]
      simp only [q,eval_add,eval_mul,eval_pow,eval_C,eval_X]
      rw [add_mul,mul_assoc α,mul_assoc t,hpow,hp,mul_one]
    have he := even_pole_section_reciprocal_eval g k hk A B hA hB x (q.eval x) hx0
    rw [hq] at he
    simpa only [H,eval_add,eval_mul,eval_C,eval_X] using he
  have hh := rootEval_reciprocal_weighted F G (A+B*q) H k hr hval
  have hprod : rootEval F X = -c/α^2 := by
    rw [even_degree_root_product F hFn hs (g+1) (by omega),h0,hFC]
  rw [hprod] at hh
  rw [pencilDet_eq_rootEval _ _ hFn hs,pencilDet_eq_rootEval _ _ hGn hs']
  rw [←hh,div_pow,←pow_mul]
  field_simp [hα]
  <;> ring
end DotFaltReciprocity
end

-- FaltReciprocalPrincipalEvenCap
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem reciprocal_principal_ratio_even_cap (g k : ℕ) (hg : 0<g) (hk : g+1≤k)
    (c α t : K) (hc : c≠0) (hα : α≠0) (A B v r : K[X])
    (hA : A.natDegree≤k) (hB : B.natDegree≤k-(g+1)) (hBn : B≠0)
    (hr : r.Monic) (hrD : r.natDegree=g+1)
    (hBs : B.Splits) (hNn : A^2-B^2*(X^(2*g+1)+C c)≠0)
    (hNs : (A^2-B^2*(X^(2*g+1)+C c)).Splits)
    (hcap : (A^2-B^2*(X^(2*g+1)+C c)).natDegree≤2*k)
    (hcoord : ∀ z : K, (A^2-B^2*(X^(2*g+1)+C c)).eval z=0 →
        B.eval z≠0 ∧ v.eval z=A.eval z/B.eval z)
    (hWr : A+B*r≠0) (hWrs : (A+B*r).Splits)
    (hFrs : (r^2-(X^(2*g+1)+C c)).Splits)
    (hWq : A+B*(C α*X^(g+1)+C t*X^g)≠0)
    (hWqs : (A+B*(C α*X^(g+1)+C t*X^g)).Splits)
    (hFqs : ((C α*X^(g+1)+C t*X^g)^2-(X^(2*g+1)+C c) : K[X]).Splits)
    (hGs : (C (-c⁻¹)*(((C α*X^(g+1)+C t*X^g)^2-(X^(2*g+1)+C c) : K[X]).reflect (2*g+2))).Splits) :
    let f : K[X] := X^(2*g+1)+C c
    let q : K[X] := C α*X^(g+1)+C t*X^g
    let N := A^2-B^2*f
    let G := C (-c⁻¹)*((q^2-f).reflect (2*g+2))
    let H := A.reflect k+(B.reflect (k-(g+1)))*(C α+C t*X)
    (-c)^k*pencilDet G H*principalPencilProduct N v r =
      pencilDet (r^2-f) (A+B*r)*(α^(2*k-N.natDegree)*principalPencilProduct N v q) := by
  intro f q N G H
  have hHi : (C α*X^(g+1) : K[X]).natDegree=g+1 := natDegree_C_mul_X_pow _ _ hα
  have hlo : (C t*X^g : K[X]).natDegree<(C α*X^(g+1) : K[X]).natDegree :=
    by rw [hHi]; exact (natDegree_C_mul_X_pow_le _ _).trans_lt (Nat.lt_succ_self _)
  have hqD : q.natDegree=g+1 := (natDegree_add_eq_left_of_natDegree_lt hlo).trans hHi
  have hqC : q.leadingCoeff=α := by
    change (C α*X^(g+1)+C t*X^g : K[X]).leadingCoeff=α
    rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hlo),leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]
  have hqN : q≠0 := fun he => hα (by rw [←hqC,he,leadingCoeff_zero])
  have hf : f.Monic := monic_X_pow_add_C _ (by omega)
  have hfD : f.natDegree=2*(g+1)-1 := by dsimp [f]; rw [natDegree_X_pow_add_C]; omega
  have h := principalPencilDetRatio (g+1) (by omega) A B f v q r hBn hqN hr.ne_zero hqD hrD
    hf hfD hWq hWr hBs hWqs hWrs hFqs hFrs hNn hNs hcoord
  change q.leadingCoeff^N.natDegree*pencilDet (q^2-f) (A+B*q)*principalPencilProduct N v r=
    r.leadingCoeff^N.natDegree*pencilDet (r^2-f) (A+B*r)*principalPencilProduct N v q at h
  rw [hqC,hr.leadingCoeff,one_pow,one_mul] at h
  have ht := reciprocal_pencil_norm_transfer g k hg hk c α t hc hα A B hA hB hFqs hGs
  change α^(2*k)*pencilDet (q^2-f) (A+B*q)=(-c)^k*pencilDet G H at ht
  rw [←ht]
  have hNcap : N.natDegree≤2*k := hcap
  calc
    _ = α^(2*k-N.natDegree)*(α^N.natDegree*pencilDet (q^2-f) (A+B*q)*principalPencilProduct N v r) := by
      have hpow : α^(2*k)=α^(2*k-N.natDegree)*α^N.natDegree := by rw [←pow_add,Nat.sub_add_cancel hNcap]
      rw [hpow]
      ring
    _ = _ := by rw [h]; ring
end DotFaltReciprocity
end

-- FaltParamPrincipalProduct
section
open Polynomial
namespace DotFaltReciprocity
variable {K L : Type*} [Field K] [Field L]
noncomputable def paramPrincipalProduct (N v : K[X]) (q : (K[X])[X]) : K[X] :=
  (N.roots.map fun z => C (v.eval z)+q.eval (C z)).prod
theorem map_param_principal_product (e : K[X] →+* L) (N v : K[X])
    (q : (K[X])[X]) (hN : N.Splits) :
    e (paramPrincipalProduct N v q) =
      principalPencilProduct (N.map (e.comp C)) (v.map (e.comp C)) (q.map e) := by
  let j : K →+* L := e.comp C
  unfold paramPrincipalProduct principalPencilProduct
  rw [map_multiset_prod,Multiset.map_map,hN.roots_map j,Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro z _
  simp only [Function.comp_apply,map_add]
  have hv : (v.map j).eval (j z)=j (v.eval z) := by
    rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
  have hq : (q.map e).eval (e (C z))=e (q.eval (C z)) := by
    rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
  rw [hv,show j z=e (C z) from rfl,hq]
  rfl
theorem leading_reciprocal_parameter_ne_zero (a b : K) (ha : a≠0) :
    (C b-C a*X : K[X])≠0 := by
  intro h
  have h1 := congrArg (fun P : K[X] => P.coeff 1) h
  exact ha (by simpa only [coeff_sub,coeff_C_mul,coeff_X_one,coeff_C,one_ne_zero,
    if_false,coeff_zero,mul_one,zero_sub,neg_eq_zero] using h1)
end DotFaltReciprocity
end

-- FaltUniversalReciprocalPrincipalRatio
section
open Polynomial
namespace DotFaltReciprocity
variable {K L : Type*} [Field K] [Field L] [IsAlgClosed L]
theorem reciprocal_principal_ratio_over_parameter
    (e : K[X] →+* L) (he : Function.Injective e) (g k : ℕ)
    (hg : 0<g) (hk : g+1≤k) (c a b : K) (hc : c≠0) (ha : a≠0)
    (A B V : K[X]) (hA : A.natDegree≤k) (hB : B.natDegree≤k-(g+1)) (hBn : B≠0)
    (hNn : A^2-B^2*(X^(2*g+1)+C c)≠0)
    (hNs : (A^2-B^2*(X^(2*g+1)+C c)).Splits)
    (hcap : (A^2-B^2*(X^(2*g+1)+C c)).natDegree≤2*k)
    (hcoord : ∀ z : K, (A^2-B^2*(X^(2*g+1)+C c)).eval z=0 →
      B.eval z≠0 ∧ V.eval z=A.eval z/B.eval z) :
    let F : K[X] := X^(2*g+1)+C c
    let N := A^2-B^2*F
    let α : K[X] := C b-C a*X
    let q : (K[X])[X] := C α*X^(g+1)+C (X:K[X])*X^g
    let r : (K[X])[X] := X^(g+1)+C (X:K[X])
    let f : (K[X])[X] := X^(2*g+1)+C (C c)
    let G := C (C (-c)⁻¹)*((q^2-f).reflect (2*g+2))
    let H := (A.map C).reflect k+(B.map C).reflect (k-(g+1))*(C α+C (X:K[X])*X)
    let R := r^2-f
    let J := A.map C+B.map C*r
    G.Monic → R.Monic → (A.map C+B.map C*q).map e≠0 → J.map e≠0 →
    C ((-c)^k)*(Algebra.norm (K[X]) (AdjoinRoot.mk G H))*paramPrincipalProduct N V r =
      (Algebra.norm (K[X]) (AdjoinRoot.mk R J))*(α^(2*k-N.natDegree)*paramPrincipalProduct N V q) := by
  intro F N α q r f G H R J hG hR hqnz hrnz
  let j : K →+* L := e.comp C
  have hj : Function.Injective j := j.injective
  have jdeg (P : K[X]) : (P.map j).natDegree=P.natDegree := natDegree_map_eq_of_injective hj P
  have jnz (P : K[X]) (hp : P≠0) : P.map j≠0 :=
    fun hz => hp (Polynomial.map_injective j hj (hz.trans (Polynomial.map_zero j).symm))
  have hFM : F.map j=(X^(2*g+1)+C (j c):L[X]) := by simp [F]
  have hNM : N.map j=(A.map j)^2-(B.map j)^2*(X^(2*g+1)+C (j c)) := by simp [N,hFM]
  have evalj (P : K[X]) (z : K) : (P.map j).eval (j z)=j (P.eval z) := by
    rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
  have hcoord' (z : L) (hz : (N.map j).eval z=0) :
      (B.map j).eval z≠0 ∧ (V.map j).eval z=(A.map j).eval z/(B.map j).eval z := by
    have hroot : z∈(N.map j).roots :=
      (mem_roots (jnz _ hNn)).mpr hz
    rw [hNs.roots_map j] at hroot
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hroot
    have hw' : N.eval w=0 := (mem_roots hNn).mp hw
    obtain ⟨h₁,h₂⟩ := hcoord w hw'
    rw [evalj,evalj,evalj,h₂,map_div₀]
    exact ⟨fun hh => h₁ (hj (hh.trans (map_zero j).symm)),rfl⟩
  have hα : e α≠0 :=
    fun h => leading_reciprocal_parameter_ne_zero a b ha (he (h.trans (map_zero e).symm))
  have hqM : q.map e = C (e α)*X^(g+1)+C (e X)*X^g := by simp [q]
  have hrM : r.map e = X^(g+1)+C (e X) := by simp [r]
  have hfM : f.map e = (X^(2*g+1)+C (j c):L[X]) := by simp [f,j]
  have hmR : (r.map e).Monic := by
    rw [hrM]
    exact monic_X_pow_add_C _ (by omega)
  have hdR : (r.map e).natDegree=g+1 := by rw [hrM,natDegree_X_pow_add_C]
  have hEq := reciprocal_principal_ratio_even_cap g k hg hk (j c) (e α) (e X)
    (fun hz => hc (hj (hz.trans (map_zero j).symm))) hα
    (A.map j) (B.map j) (V.map j) (r.map e)
    (by rwa [jdeg]) (by rwa [jdeg]) (jnz _ hBn)
    hmR hdR (IsAlgClosed.splits _) (by rw [←hNM]; exact jnz _ hNn)
    (IsAlgClosed.splits _) (by rwa [←hNM,jdeg])
    (by rw [←hNM]; exact hcoord')
    (by simpa [J,Polynomial.map_map,j] using hrnz) (IsAlgClosed.splits _)
    (IsAlgClosed.splits _) (by simpa [Polynomial.map_map,j,hqM] using hqnz)
    (IsAlgClosed.splits _) (IsAlgClosed.splits _) (IsAlgClosed.splits _)
  dsimp only at hEq
  rw [←hNM,jdeg N] at hEq
  have hGmap : G.map e =
      C (-(j c)⁻¹)*(((q.map e)^2-(X^(2*g+1)+C (j c))).reflect (2*g+2)) := by
    simp only [G,Polynomial.map_mul,Polynomial.map_C,←reflect_map,
      Polynomial.map_sub,Polynomial.map_pow,hfM]
    change C (j ((-c)⁻¹))*_ = _
    rw [map_inv₀,map_neg,inv_neg]
  rw [←hqM,←hGmap] at hEq
  apply he
  simp only [map_mul,map_pow,map_param_principal_product e N V _ hNs,
    map_norm_mk_ring e G H hG,map_norm_mk_ring e R J hR]
  rw [←monic_pencilDet_eq_norm _ _ (hG.map e), ←monic_pencilDet_eq_norm _ _ (hR.map e)]
  simpa only [H,R,J,f,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,
    Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_map,
    reflect_map, RingHom.comp_apply,map_inv₀,map_neg, ←hrM, ←hqM,j] using hEq
end DotFaltReciprocity
end

-- FaltParamSectionNonzero
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem param_affine_section_ne_zero (A B Q P : K[X]) (hB : B≠0) (hP : P≠0) :
    A.map C+B.map C*(Q.map C+P.map C*C (X:K[X])) ≠ 0 := by
  intro h
  have hQ (t : K) (F : K[X]) : (F.map C).map (evalRingHom t) = F := by
    rw [Polynomial.map_map]
    have he : (evalRingHom t).comp (C : K →+* K[X]) = RingHom.id K := by
      ext z
      change (C z : K[X]).eval t = z
      exact eval_C
    rw [he,Polynomial.map_id]
  have hEval (t : K) : A+B*(Q+P*C t)=0 := by
    have ht : evalRingHom t (X : K[X]) = t := eval_X
    have hz := congrArg (Polynomial.map (evalRingHom t)) h
    simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_zero,
      ht,hQ] using hz
  have h₀ := hEval 0
  have h₁ := hEval 1
  simp only [map_zero,mul_zero,add_zero] at h₀
  simp only [map_one,mul_one] at h₁
  have hBP : B*P=0 := by linear_combination h₁-h₀
  exact (mul_ne_zero hB hP) hBP
theorem param_reference_section_ne_zero (g : ℕ) (A B : K[X]) (hB : B≠0) :
    A.map C+B.map C*(X^(g+1)+C (X:K[X])) ≠ 0 := by
  simpa only [Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one,one_mul] using
    (param_affine_section_ne_zero A B (X^(g+1)) 1 hB one_ne_zero)
theorem param_reciprocal_section_ne_zero (g : ℕ) (A B : K[X]) (hB : B≠0) (a b : K) :
    A.map C+B.map C*(C (C b-C a*X)*X^(g+1)+C (X:K[X])*X^g) ≠ 0 := by
  have hp : (X^g*(1-C a*X):K[X])≠0 := by
    refine mul_ne_zero (pow_ne_zero _ X_ne_zero) ?_
    intro h
    have hz := congrArg (fun p : K[X] => p.eval 0) h
    simpa using hz
  have hs : (C (C b-C a*X)*X^(g+1)+C (X:K[X])*X^g : (K[X])[X]) =
      ((C b*X^(g+1):K[X]).map C)+(X^g*(1-C a*X):K[X]).map C*C (X:K[X]) := by
    simp only [map_sub, map_mul,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_one,pow_succ]
    ring
  rw [hs]
  exact param_affine_section_ne_zero A B _ _ hB hp
end DotFaltReciprocity
end

-- FaltReciprocalLineReflectRing
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [CommRing K] [Nontrivial K]
theorem high_reciprocal_line_reflect_ring (g : ℕ) (c α t : K) :
    let Q : K[X] := C α*X^(g+1)+C t*X^g
    let F : K[X] := Q^2-(X^(2*g+1)+C c)
    F.reflect (2*g+2)=(C α+C t*X)^2-(X+C c*X^(2*g+2)) := by
  intro Q F
  have hqD : Q.natDegree≤g+1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_C_mul_X_pow_le _ _) ((natDegree_C_mul_X_pow_le _ _).trans (by omega))
  have hrevQ : Q.reflect (g+1)=C α+C t*X := by
    have h₁ : revAt (g+1) (g+1)=0 := by rw [revAt_le le_rfl,Nat.sub_self]
    have h₂ : revAt (g+1) g=1 := by rw [revAt_le (by omega)]; omega
    simp only [Q,reflect_add,reflect_C_mul_X_pow,h₁,h₂,pow_zero,pow_one,mul_one]
  have hrevF :
      (X^(2*g+1)+C c : K[X]).reflect (2*g+2)=X+C c*X^(2*g+2) := by
    have h₁ : revAt (2*g+2) (2*g+1)=1 := by rw [revAt_le (by omega)]; omega
    simp only [reflect_add,reflect_monomial,h₁,pow_one,reflect_C]
  have hsub (A B : K[X]) (n : ℕ) :
      (A-B).reflect n=A.reflect n-B.reflect n := by ext i; simp only [coeff_reflect,coeff_sub]
  change (Q^2-(X^(2*g+1)+C c)).reflect (2*g+2)=_
  rw [hsub,hrevF,pow_two,show 2*g+2=(g+1)+(g+1) by omega,
    reflect_mul Q Q hqD hqD,hrevQ,pow_two]
end DotFaltIncidence
end

-- FaltActualReciprocalPrincipalParameter
section
open Polynomial
namespace DotFaltReciprocity
open DotFaltIncidence
variable {K : Type*} [Field K]
theorem reciprocal_principal_parameter_at_closed_point
    (g k : ℕ) (hg : 0<g) (hk : g+1≤k) (c a b : K) (hc : c≠0) (ha : a≠0)
    (hQ : b^2=a+c*a^(2*g+2))
    (A B : K[X]) (hA : A.natDegree≤k) (hB : B.natDegree≤k-(g+1)) (hBn : B≠0)
    (hcop : IsCoprime A B)
    (hNn : A^2-B^2*(X^(2*g+1)+C c)≠0)
    (hNs : (A^2-B^2*(X^(2*g+1)+C c)).Splits)
    (hcap : (A^2-B^2*(X^(2*g+1)+C c)).natDegree≤2*k) :
    let F : K[X] := X^(2*g+1)+C c
    let N := A^2-B^2*F
    let α : K[X] := C b-C a*X
    let q : (K[X])[X] := C α*X^(g+1)+C (X:K[X])*X^g
    let r : (K[X])[X] := X^(g+1)+C (X:K[X])
    let f : (K[X])[X] := X^(2*g+1)+C (C c)
    let G := C (C (-c)⁻¹)*((q^2-f).reflect (2*g+2))
    let H := (A.map C).reflect k+(B.map C).reflect (k-(g+1))*(C α+C (X:K[X])*X)
    let R := r^2-f
    let J := A.map C+B.map C*r
    ∃ V : K[X], (∀ z : K, N.eval z=0 → B.eval z≠0 ∧ V.eval z=A.eval z/B.eval z) ∧
      C ((-c)^k)*(Algebra.norm (K[X]) (AdjoinRoot.mk G H))*paramPrincipalProduct N V r =
        (Algebra.norm (K[X]) (AdjoinRoot.mk R J))*(α^(2*k-N.natDegree)*paramPrincipalProduct N V q) := by
  intro F N α q r f G H R J
  let M := FractionRing K[X]
  let L := AlgebraicClosure M
  let e : K[X] →+* L := (algebraMap M L).comp (algebraMap K[X] M)
  have he : Function.Injective e := (algebraMap M L).injective.comp
    (IsFractionRing.injective K[X] M)
  obtain ⟨V,_,hcoord,_⟩ := principal_span_norm_compatible_ordinate A B F hcop
  refine ⟨V,hcoord,?_⟩
  apply reciprocal_principal_ratio_over_parameter e he g k hg hk c a b hc ha A B V
    hA hB hBn hNn hNs hcap hcoord
  · let Q : (K[X])[X] := C (C b)+C (X:K[X])*(X-C (C a))
    have hQ' : (C b : K[X])^2 =
        (X+C (C c)*X^(2*g+2):(K[X])[X]).eval (C a) := by
      simpa only [eval_add,eval_X,eval_mul,eval_C,eval_pow,map_add,map_mul,map_pow] using congrArg (C : K →+* K[X]) hQ
    obtain ⟨S,hS,hmS⟩ := reciprocal_pencil_residual_ring (2*g+2) (by omega)
      (C a) (C b) (X:K[X]) (C c) (C c⁻¹)
      (by rw [←C_mul,inv_mul_cancel₀ hc,C_1]) hQ'
    have hQ'' : C α+C (X:K[X])*X=Q := by
      dsimp [α,Q]
      rw [map_sub,map_mul]
      ring
    change (C (C (-c)⁻¹)*((q^2-f).reflect (2*g+2))).Monic
    have Hre := high_reciprocal_line_reflect_ring g (C c) α (X:K[X])
    change (q^2-f).reflect (2*g+2)=(C α+C (X:K[X])*X)^2-
      (X+C (C c)*X^(2*g+2)) at Hre
    rw [Hre,hQ'',inv_neg,map_neg,map_neg]
    rw [show -C (C c⁻¹)*(Q^2-(X+C (C c)*X^(2*g+2))) =
      C (C c⁻¹)*((X+C (C c)*X^(2*g+2))-Q^2) by ring]
    change C (C c⁻¹)*((X+C (C c)*X^(2*g+2))-Q^2)=_ at hS
    rw [hS]
    exact (monic_X_sub_C (C a)).mul hmS
  · have hm : r.Monic := monic_X_pow_add_C _ (by omega)
    have hd : f.natDegree < (r^2).natDegree := by
      dsimp [f,r]
      rw [natDegree_X_pow_add_C,hm.natDegree_pow,natDegree_X_pow_add_C]
      omega
    exact (leadingCoeff_sub_of_degree_lt (degree_lt_degree hd)).trans (hm.pow 2)
  · exact fun hz => param_reciprocal_section_ne_zero g A B hBn a b
      (Polynomial.map_injective e he (hz.trans (Polynomial.map_zero e).symm))
  · exact fun hz => param_reference_section_ne_zero g A B hBn
      (Polynomial.map_injective e he (hz.trans (Polynomial.map_zero e).symm))
end DotFaltReciprocity
end

-- FaltScalarContentParamNorm
section
open Polynomial
namespace DotFaltReciprocity
variable {K L : Type*} [Field K] [Field L]
noncomputable def paramScalarProduct (D : K[X]) (F : (K[X])[X]) : K[X] :=
  (D.roots.map fun z => F.eval (C z)).prod
theorem map_param_scalar_product (e : K[X] →+* L) (D : K[X])
    (F : (K[X])[X]) (hD : D.Splits) :
    e (paramScalarProduct D F) = rootEval (D.map (e.comp C)) (F.map e) := by
  let j : K →+* L := e.comp C
  unfold paramScalarProduct rootEval
  rw [map_multiset_prod,Multiset.map_map,hD.roots_map j,Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro z _
  simp only [Function.comp_apply]
  change e (F.eval (C z)) = (F.map e).eval (e (C z))
  rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
theorem reciprocal_content_param_norm (n : ℕ) (c : K) (hc : c≠0)
    (F G : (K[X])[X]) (hF : F.natDegree≤n) (hF0 : F.eval 0=C (-c))
    (hG : G=C (C (-c⁻¹))*F.reflect n) (hm : G.Monic) (hGn : G.natDegree=n)
    (D : K[X]) (hD : D.Splits) :
    C ((-c)^D.natDegree)*
      Algebra.norm (K[X]) (AdjoinRoot.mk G ((D.map C).reflect D.natDegree)) =
      (C D.leadingCoeff)^n*paramScalarProduct D F := by
  let M := FractionRing K[X]
  let L := AlgebraicClosure M
  let e : K[X] →+* L := (algebraMap M L).comp (algebraMap K[X] M)
  let j : K →+* L := e.comp C
  have he : Function.Injective e := (algebraMap M L).injective.comp
    (IsFractionRing.injective K[X] M)
  have hj : Function.Injective j := j.injective
  have hFM : (F.map e).natDegree≤n := by rwa [natDegree_map_eq_of_injective he F]
  have hFM₀ : (F.map e).eval 0=-(j c) := by
    have hh : (F.map e).eval (e (0:K[X]))=e (F.eval 0) := by
      rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
    simpa only [map_zero,hF0,map_neg,j,RingHom.comp_apply] using hh
  have hGM : G.map e=C (-(j c)⁻¹)*(F.map e).reflect n := by
    rw [hG,Polynomial.map_mul,Polynomial.map_C,←reflect_map]
    have hi : e (C c⁻¹)=(e (C c))⁻¹ := map_inv₀ j c
    simp only [map_neg,j,RingHom.comp_apply,hi]
  have hcj : j c≠0 := fun hz => hc (hj (hz.trans (map_zero j).symm))
  have hh := reciprocal_scalar_reflect_norm n (j c) hcj (F.map e) (G.map e)
    (D.map j) hFM hFM₀ hGM (hm.map e) (IsAlgClosed.splits _) ((hm.natDegree_map e).trans hGn) (hD.map j)
  rw [natDegree_map_eq_of_injective hj D,leadingCoeff_map_of_injective hj] at hh
  apply he
  rw [map_mul,map_mul,map_pow,map_norm_mk_ring e _ _ hm,map_param_scalar_product e D F hD]
  simpa only [j,RingHom.comp_apply,map_neg,map_pow,reflect_map,Polynomial.map_map] using hh
end DotFaltReciprocity
end
