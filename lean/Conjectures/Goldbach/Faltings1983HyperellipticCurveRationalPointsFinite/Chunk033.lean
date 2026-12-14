import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk032

-- FaltNormalizedGoodDetInField
section
open Polynomial
open scoped Padic
namespace DotFaltReciprocity
variable (p : ℕ) [Fact (Nat.Prime p)]
noncomputable def liftUnitDisk (z : (PadicAlgCl p)) (hz : ‖z‖≤1) : (ClosedPointIntegers p) :=
  ⟨z,by
    rw [(PadicAlgCl.valued p).v.mem_valuationSubring_iff]
    rw [←PadicAlgCl.valuation_coe] at hz
    exact_mod_cast hz⟩
theorem normalized_integral_lift_is_primitive (A B : (PadicAlgCl p)[X])
    (hA : ∀ i,‖A.coeff i‖≤1) (hB : ∀ i,‖B.coeff i‖≤1)
    (hU : (∃ i,A.coeff i=1) ∨ (∃ i,B.coeff i=1)) :
    (closedPointIntegerPolynomial p A hA).map (IsLocalRing.residue (ClosedPointIntegers p))≠0 ∨
      (closedPointIntegerPolynomial p B hB).map (IsLocalRing.residue (ClosedPointIntegers p))≠0 := by
  rcases hU with ⟨i,hi⟩ | ⟨i,hi⟩
  · exact Or.inl (closed_point_int_poly_primitive p A hA i hi)
  · exact Or.inr (closed_point_int_poly_primitive p B hB i hi)
theorem normalized_good_affine_det_exact
    (g : ℕ) (hg : 0<g) (x y c : (PadicAlgCl p)) (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (hc : y^2=x^(2*g+1)+c) (hC : ‖c‖=1) (h₂ : ‖(2:(PadicAlgCl p))‖=1)
    (hd : ‖((2*g+1:ℕ):(PadicAlgCl p))‖=1)
    (A B : (PadicAlgCl p)[X]) (hA : ∀ i,‖A.coeff i‖≤1) (hB : ∀ i,‖B.coeff i‖≤1)
    (hU : (∃ i,A.coeff i=1) ∨ (∃ i,B.coeff i=1)) :
    let q : ((PadicAlgCl p)[X])[X] := C (C y)+(X-C (C x))*(X^g+C (X:(PadicAlgCl p)[X]))
    let f : ((PadicAlgCl p)[X])[X] := X^(2*g+1)+C (C c)
    (Algebra.norm ((PadicAlgCl p)[X]) (AdjoinRoot.mk (q^2-f) (A.map C+B.map C*q))).gaussNorm
      (normRingSeminorm (PadicAlgCl p)) 1=‖A.eval x+B.eval x*y‖ := by
  intro q f
  let x₀ := liftUnitDisk p x hx
  let y₀ := liftUnitDisk p y hy
  let c₀ := liftUnitDisk p c hC.le
  let A₀ := closedPointIntegerPolynomial p A hA
  let B₀ := closedPointIntegerPolynomial p B hB
  have hEq : y₀^2=(X^(2*g+1)+C c₀ : (ClosedPointIntegers p)[X]).eval x₀ := by
    apply (show Function.Injective (closedPointIntegersEmbedding p) from Subtype.val_injective)
    simp only [eval_add,eval_pow,eval_X,eval_C,map_pow,map_add]
    exact hc
  have hPrim := normalized_integral_lift_is_primitive p A B hA hB hU
  have h := closed_point_affine_norm_exact_in_field p g hg x₀ y₀ c₀ A₀ B₀ hEq hC h₂ hd hPrim
  have hAm : A₀.map (closedPointIntegersEmbedding p)=A := closed_point_integer_poly_map p A hA
  have hBm : B₀.map (closedPointIntegersEmbedding p)=B := closed_point_integer_poly_map p B hB
  have hEval (P : (ClosedPointIntegers p)[X]) : (closedPointIntegersEmbedding p) (P.eval x₀)=(P.map (closedPointIntegersEmbedding p)).eval x := by
    rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
    rfl
  dsimp only at h
  simp only [map_add,map_mul,hEval,hAm,hBm] at h
  exact h
theorem normalized_good_reference_det_exact
    (g : ℕ) (c : (PadicAlgCl p)) (hc : ‖c‖≤1)
    (A B : (PadicAlgCl p)[X]) (hA : ∀ i,‖A.coeff i‖≤1) (hB : ∀ i,‖B.coeff i‖≤1)
    (hU : (∃ i,A.coeff i=1) ∨ (∃ i,B.coeff i=1)) :
    let q : ((PadicAlgCl p)[X])[X] := X^(g+1)+C (X:(PadicAlgCl p)[X])
    let f : ((PadicAlgCl p)[X])[X] := X^(2*g+1)+C (C c)
    (Algebra.norm ((PadicAlgCl p)[X]) (AdjoinRoot.mk (q^2-f) (A.map C+B.map C*q))).gaussNorm
      (normRingSeminorm (PadicAlgCl p)) 1=1 := by
  intro q f
  let c₀ := liftUnitDisk p c hc
  let A₀ := closedPointIntegerPolynomial p A hA
  let B₀ := closedPointIntegerPolynomial p B hB
  have hPrim := normalized_integral_lift_is_primitive p A B hA hB hU
  have h := closed_point_reference_norm_unit_in_field p g c₀ A₀ B₀ hPrim
  have hAm : A₀.map (closedPointIntegersEmbedding p)=A := closed_point_integer_poly_map p A hA
  have hBm : B₀.map (closedPointIntegersEmbedding p)=B := closed_point_integer_poly_map p B hB
  dsimp only at h
  rw [hAm,hBm] at h
  exact h
theorem normalized_good_reciprocal_det_exact
    (g : ℕ) (hg : 0<g) (x y c : (PadicAlgCl p)) (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (hc : y^2=x+c*x^(2*g+2)) (hC : ‖c‖=1) (h₂ : ‖(2:(PadicAlgCl p))‖=1)
    (hd : ‖((2*g+1:ℕ):(PadicAlgCl p))‖=1)
    (A B : (PadicAlgCl p)[X]) (hA : ∀ i,‖A.coeff i‖≤1) (hB : ∀ i,‖B.coeff i‖≤1)
    (hU : (∃ i,A.coeff i=1) ∨ (∃ i,B.coeff i=1)) :
    let q : ((PadicAlgCl p)[X])[X] := C (C y)+C (X:(PadicAlgCl p)[X])*(X-C (C x))
    let f : ((PadicAlgCl p)[X])[X] := X+C (C c)*X^(2*g+2)
    (Algebra.norm ((PadicAlgCl p)[X]) (AdjoinRoot.mk (C (C c⁻¹)*(f-q^2)) (A.map C+B.map C*q))).gaussNorm
      (normRingSeminorm (PadicAlgCl p)) 1=‖A.eval x+B.eval x*y‖ := by
  intro q f
  let x₀ := liftUnitDisk p x hx
  let y₀ := liftUnitDisk p y hy
  let c₀ := liftUnitDisk p c hC.le
  have hInv : ‖c⁻¹‖≤1 := by rw [norm_inv,hC,inv_one]
  let cI := liftUnitDisk p c⁻¹ hInv
  have hI : cI*c₀=1 := by
    apply (show Function.Injective (closedPointIntegersEmbedding p) from Subtype.val_injective)
    change c⁻¹*c=1
    exact inv_mul_cancel₀ (norm_pos_iff.mp (by rw [hC]; exact zero_lt_one))
  let A₀ := closedPointIntegerPolynomial p A hA
  let B₀ := closedPointIntegerPolynomial p B hB
  have hEq : y₀^2=(X+C c₀*X^(2*g+2) : (ClosedPointIntegers p)[X]).eval x₀ := by
    apply (show Function.Injective (closedPointIntegersEmbedding p) from Subtype.val_injective)
    simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C,map_mul,map_pow,map_add]
    exact hc
  have hPrim := normalized_integral_lift_is_primitive p A B hA hB hU
  have h := closed_point_reciprocal_norm_exact_in_field p g hg x₀ y₀ c₀ cI hI A₀ B₀ hEq h₂ hd hPrim
  have hAm : A₀.map (closedPointIntegersEmbedding p)=A := closed_point_integer_poly_map p A hA
  have hBm : B₀.map (closedPointIntegersEmbedding p)=B := closed_point_integer_poly_map p B hB
  have hEval (P : (ClosedPointIntegers p)[X]) : (closedPointIntegersEmbedding p) (P.eval x₀)=(P.map (closedPointIntegersEmbedding p)).eval x := by
    rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
    rfl
  dsimp only at h
  simp only [map_add,map_mul,hEval,hAm,hBm] at h
  exact h
end DotFaltReciprocity
end

-- FaltGoodAffineFullSectionActual
section
open Polynomial
open scoped Padic
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
variable (p : ℕ) [Fact (Nat.Prime p)]
theorem good_affine_full_section_actual (g k : ℕ) (hg : 0<g) (c : (PadicAlgCl p))
    (hc : ‖c‖=1) (h₂ : ‖(2:(PadicAlgCl p))‖=1) (hd : ‖((2*g+1:ℕ):(PadicAlgCl p))‖=1)
    (a b : (PadicAlgCl p)) (D A B : (PadicAlgCl p)[X]) (y : (PadicAlgCl p) → (PadicAlgCl p)) :
     ‖a‖≤1 → b^2=a^(2*g+1)+c → D≠0 → B≠0 → IsCoprime A B →
    let f : (PadicAlgCl p)[X] := X^(2*g+1)+C c
    let N := A^2-B^2*f
    N≠0 → D.Splits → N.Splits → 2*D.natDegree+N.natDegree≤2*k →
    (∀ z∈D.roots,y z^2=f.eval z) →
    (D*A).natDegree≤k → (D*B).natDegree≤k-(g+1) →
    (∀ i,‖(D*A).coeff i‖≤1) → (∀ i,‖(D*B).coeff i‖≤1) →
    ((∃ i,(D*A).coeff i=1) ∨ (∃ i,(D*B).coeff i=1)) →
    (D*A).eval a+(D*B).eval a*b≠0 →
    ∃ W : (PadicAlgCl p)[X], N∣f-W^2 ∧
      (∀ z : (PadicAlgCl p),N.eval z=0 → B.eval z≠0 ∧ W.eval z=A.eval z/B.eval z) ∧
      let e := 2*k-(2*D.natDegree+N.natDegree)
      let δ := fun t => (fullPencilPoint W y t).elim (graphDistanceToInfinity g a b)
        (fun P => localProjectiveGraphDistance g a b P.1 P.2)
      |Real.log ((cappedFullSupport D N e).map δ).prod-
        Real.log ‖(D*A).eval a+(D*B).eval a*b‖|≤0 := by
  let hna := PadicAlgCl.isNonarchimedean p
  have hcC : c≠0 := norm_pos_iff.mp (by rw [hc]; exact zero_lt_one)
  have hcK : ‖c‖≤1 := hc.le
  intro ha hab hD hB hcop f N hN hDs hNs hcap hy hAdeg hBdeg hA hB' hu hNZ
  let e := 2*k-(2*D.natDegree+N.natDegree)
  let q : ((PadicAlgCl p)[X])[X] := C (C b)+(X-C (C a))*(X^g+C (X:(PadicAlgCl p)[X]))
  let r : ((PadicAlgCl p)[X])[X] := X^(g+1)+C (X:(PadicAlgCl p)[X])
  let ff : ((PadicAlgCl p)[X])[X] := X^(2*g+1)+C (C c)
  let Dt := Algebra.norm ((PadicAlgCl p)[X]) (AdjoinRoot.mk (q^2-ff) ((D*A).map C+(D*B).map C*q))
  let Dr := Algebra.norm ((PadicAlgCl p)[X]) (AdjoinRoot.mk (r^2-ff) ((D*A).map C+(D*B).map C*r))
  have hf : f.map C=ff := by simp [f,ff]
  obtain ⟨V,hV,hrec⟩ := affine_param_reciprocity_with_content g hg c a b A B D
    hB hcop hDs hN hNs
  change Dt*(paramScalarProduct D (r^2-ff)*paramPrincipalProduct N V r) =
    Dr*(paramScalarProduct D (q^2-ff)*paramPrincipalProduct N V q) at hrec
  obtain ⟨W,hW,hWV,hq,hr⟩ := align_full_pencil_ordinate A B f hcop q r V hN hV
  rw [hq,hr] at hrec
  refine ⟨W,hW,hWV,?_⟩
  have hb := affine_ordinate_is_in_unit_disk hna g c a b hcK ha hab
  have hDt := normalized_good_affine_det_exact p g hg a b c ha hb hab hc h₂ hd (D*A) (D*B) hA hB' hu
  have hDref := normalized_good_reference_det_exact p g c hcK (D*A) (D*B) hA hB' hu
  have hDr : 0<unitGaussMeasure hna Dr := by
    change unitGaussMeasure hna Dr=1 at hDref
    rw [hDref]
    exact zero_lt_one
  have hDt' : unitGaussMeasure hna Dt=‖(D*A).eval a+(D*B).eval a*b‖*1 := by
    rw [mul_one]; exact hDt
  have hcard : (cappedFullSupport D N e).card=2*k :=
    capped_full_support_card D N k hDs hNs hcap
  have hsep := section_value_ne_zero_excludes_full_tags D N A B W y a b e hN hD hWV hNZ
  have hi := finite_full_section_comparison hna g c hcK hcC a b D N W y k e
    1 Dt Dr ‖(D*A).eval a+(D*B).eval a*b‖ 1
    hab hN hW hy hcard hsep (norm_pos_iff.mpr hNZ) zero_lt_one (by rw [map_one]; exact zero_lt_one) hDr hDt'
  have hrec' : (1:(PadicAlgCl p)[X])*Dt*
      (paramScalarProduct D (r^2-f.map C)*paramPrincipalProduct N W r) =
      Dr*((actualArchInfinityFactor g 1 a b)^e*
        (paramScalarProduct D ((fullFinitePencil g a b)^2-f.map C)*
          paramPrincipalProduct N W (fullFinitePencil g a b))) := by
    simp only [actualArchInfinityFactor,fullFinitePencil,if_pos ha,hf,one_pow,one_mul]
    exact hrec
  have j := hi hrec'
  dsimp only at j
  rw [map_one,Real.log_one,sub_zero] at j
  change unitGaussMeasure hna Dr=1 at hDref
  simpa only [hDref,hc,Real.log_one,abs_zero,mul_zero,add_zero] using j
end DotFaltIncidence
end

-- FaltGoodReciprocalFullSectionActual
section
open Polynomial
open scoped Padic
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
variable (p : ℕ) [Fact (Nat.Prime p)]
theorem good_reciprocal_full_section_actual (g k : ℕ) (hg : 0<g) (c : (PadicAlgCl p))
    (hc : ‖c‖=1) (h₂ : ‖(2:(PadicAlgCl p))‖=1) (hd : ‖((2*g+1:ℕ):(PadicAlgCl p))‖=1)
    (a b : (PadicAlgCl p)) (D A B : (PadicAlgCl p)[X]) (y : (PadicAlgCl p) → (PadicAlgCl p)) :
     g+1≤k → 1<‖a‖ → b^2=a^(2*g+1)+c → D≠0 → B≠0 → IsCoprime A B →
    let f : (PadicAlgCl p)[X] := X^(2*g+1)+C c
    let N := A^2-B^2*f
    N≠0 → D.Splits → N.Splits → 2*D.natDegree+N.natDegree≤2*k →
    (∀ z∈D.roots,y z^2=f.eval z) →
    (D*A).natDegree≤k → (D*B).natDegree≤k-(g+1) →
    (∀ i,‖(D*A).coeff i‖≤1) → (∀ i,‖(D*B).coeff i‖≤1) →
    ((∃ i,(D*A).coeff i=1) ∨ (∃ i,(D*B).coeff i=1)) →
    (D*A).eval a+(D*B).eval a*b≠0 →
    ∃ W : (PadicAlgCl p)[X], N∣f-W^2 ∧
      (∀ z : (PadicAlgCl p),N.eval z=0 → B.eval z≠0 ∧ W.eval z=A.eval z/B.eval z) ∧
      let e := 2*k-(2*D.natDegree+N.natDegree)
      let δ := fun t => (fullPencilPoint W y t).elim (graphDistanceToInfinity g a b)
        (fun P => localProjectiveGraphDistance g a b P.1 P.2)
      |Real.log ((cappedFullSupport D N e).map δ).prod-
        Real.log ‖((D*A).reflect k).eval a⁻¹+
          ((D*B).reflect (k-(g+1))).eval a⁻¹*((a⁻¹)^(g+1)*b)‖-
        Real.log (‖c‖^k)|≤0 := by
  let hna := PadicAlgCl.isNonarchimedean p
  have hcC : c≠0 := norm_pos_iff.mp (by rw [hc]; exact zero_lt_one)
  have hcK : ‖c‖≤1 := hc.le
  intro hgk ha hab hD hB hcop f N hN hDs hNs hcap hy hAdeg hBdeg hA hB' hu hNZ
  let e := 2*k-(2*D.natDegree+N.natDegree)
  let u := a⁻¹
  let v := u^(g+1)*b
  have ha₁ : 1<‖a‖ := ha
  have ha₀ : a≠0 := fun h => by rw [h,norm_zero] at ha₁; linarith
  have hu₀ : u≠0 := inv_ne_zero ha₀
  have hU : ‖u‖≤1 := by dsimp [u]; rw [norm_inv]; exact inv_le_one_of_one_le₀ ha₁.le
  have huv : v^2=u+c*u^(2*g+2) :=
    affine_to_reciprocal_field_curve g c a b ha₀ hab
  have hvM : ‖v‖≤1 :=
    (reciprocal_reference_ordinate_lt_one hna g u v c
      (by dsimp [u]; rw [norm_inv]; exact inv_lt_one_of_one_lt₀ ha) hcK huv).le
  have hdegB : (D*B).natDegree=D.natDegree+B.natDegree :=
    natDegree_mul' (mul_ne_zero (leadingCoeff_ne_zero.mpr hD) (leadingCoeff_ne_zero.mpr hB))
  let j := k-D.natDegree
  have hj : D.natDegree+j=k := by omega
  have hgj : g+1≤j := by omega
  have hAj : A.natDegree≤j := by
    by_cases hAz : A=0
    · simp [hAz]
    · have hd := natDegree_mul' (mul_ne_zero (leadingCoeff_ne_zero.mpr hD) (leadingCoeff_ne_zero.mpr hAz))
      omega
  have hBj : B.natDegree≤j-(g+1) := by omega
  have hNj : N.natDegree≤2*j := by omega
  have he : 2*j-N.natDegree=e := by omega
  let α : (PadicAlgCl p)[X] := C v-C u*X
  let q : ((PadicAlgCl p)[X])[X] := C α*X^(g+1)+C (X:(PadicAlgCl p)[X])*X^g
  let r : ((PadicAlgCl p)[X])[X] := X^(g+1)+C (X:(PadicAlgCl p)[X])
  let ff : ((PadicAlgCl p)[X])[X] := X^(2*g+1)+C (C c)
  let w : ((PadicAlgCl p)[X])[X] := C (C v)+C (X:(PadicAlgCl p)[X])*(X-C (C u))
  let Dt := Algebra.norm ((PadicAlgCl p)[X]) (AdjoinRoot.mk
    (C (C (c⁻¹))*((X+C (C c)*X^(2*g+2))-w^2))
    (((D*A).reflect k).map C+((D*B).reflect (k-(g+1))).map C*w))
  let Dr := Algebra.norm ((PadicAlgCl p)[X]) (AdjoinRoot.mk (r^2-ff) ((D*A).map C+(D*B).map C*r))
  let ev := ((D*A).reflect k).eval u+((D*B).reflect (k-(g+1))).eval u*v
  let S : (PadicAlgCl p)[X] := C ((-c)^k)
  have hf : f.map C=ff := by simp [f,ff]
  have heval : ev*a^k=(D*A).eval a+(D*B).eval a*b := by
    simpa only [ev,u,v,mul_comm b ((a⁻¹)^(g+1))] using
      even_pole_section_reciprocal_eval g k hgk (D*A) (D*B) hAdeg hBdeg a b ha₀
  have hEv : ev≠0 := fun hz => hNZ (by rw [←heval,hz,zero_mul])
  obtain ⟨V,hV,hrec⟩ := reciprocal_param_reciprocity_with_content g j hg hgj c u v hcC hu₀
    huv A B D hB hcop hDs hAj hBj hN hNs hNj
  rw [hj,he,reciprocal_full_relation_matches_determinant g c u v,
    reciprocal_full_section_matches_determinant g k u v (D*A) (D*B)] at hrec
  change S*Dt*(paramScalarProduct D (r^2-ff)*paramPrincipalProduct N V r) =
    Dr*(α^e*(paramScalarProduct D (q^2-ff)*paramPrincipalProduct N V q)) at hrec
  obtain ⟨W,hW,hWV,hq,hr⟩ := align_full_pencil_ordinate A B f hcop q r V hN hV
  rw [hq,hr] at hrec
  refine ⟨W,hW,hWV,?_⟩
  obtain ⟨hAd',hBd',hA',hB'',hu'⟩ := normalized_pair_reflect_bounds k (k-(g+1))
    (D*A) (D*B) hAdeg hBdeg hA hB' hu
  have hDt := normalized_good_reciprocal_det_exact p g hg u v c hU hvM huv hc h₂ hd
    ((D*A).reflect k) ((D*B).reflect (k-(g+1))) hA' hB'' hu'
  have hDref := normalized_good_reference_det_exact p g c hcK (D*A) (D*B) hA hB' hu
  have hDr : 0<unitGaussMeasure hna Dr := by
    change unitGaussMeasure hna Dr=1 at hDref
    rw [hDref]
    exact zero_lt_one
  have hDt' : unitGaussMeasure hna Dt=‖ev‖*1 := by
    rw [mul_one]; exact hDt
  have hS : unitGaussMeasure hna S=‖c‖^k := by
    rw [gauss_measure_apply]
    change (C ((-c)^k)).gaussNorm (normRingSeminorm (PadicAlgCl p)) 1=_
    rw [gaussNorm_C]
    change ‖(-c)^k‖=_
    rw [norm_pow,norm_neg]
  have hspos : 0<unitGaussMeasure hna S := by rw [hS]; exact pow_pos (norm_pos_iff.mpr hcC) _
  have hcard : (cappedFullSupport D N e).card=2*k :=
    capped_full_support_card D N k hDs hNs hcap
  have hsep := section_value_ne_zero_excludes_full_tags D N A B W y a b e hN hD hWV hNZ
  have hi := finite_full_section_comparison hna g c hcK hcC a b D N W y k e S Dt Dr ‖ev‖ 1
    hab hN hW hy hcard hsep (norm_pos_iff.mpr hEv) zero_lt_one hspos hDr hDt'
  have hrec' : S*Dt*
      (paramScalarProduct D (r^2-f.map C)*paramPrincipalProduct N W r) =
      Dr*((actualArchInfinityFactor g 1 a b)^e*
        (paramScalarProduct D ((fullFinitePencil g a b)^2-f.map C)*
          paramPrincipalProduct N W (fullFinitePencil g a b))) := by
    simp only [actualArchInfinityFactor,fullFinitePencil,if_neg (not_le.mpr ha),hf]
    change S*Dt*(paramScalarProduct D (r^2-ff)*paramPrincipalProduct N W r) =
      Dr*(α^e*(paramScalarProduct D (q^2-ff)*paramPrincipalProduct N W q))
    exact hrec
  have j := hi hrec'
  dsimp only at j
  rw [hS] at j
  change unitGaussMeasure hna Dr=1 at hDref
  simpa only [hDref,hc,Real.log_one,abs_zero,mul_zero,add_zero] using j
end DotFaltIncidence
end

-- FaltNormalizedGraphSection
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
structure NormalizedGraphSection (g k : ℕ) (c : K) where
  D : K[X]
  A : K[X]
  B : K[X]
  y : K → K
  d_ne : D ≠ 0
  b_ne : B ≠ 0
  cop : IsCoprime A B
  n_ne : A^2-B^2*(X^(2*g+1)+C c) ≠ 0
  cap : 2*D.natDegree+(A^2-B^2*(X^(2*g+1)+C c)).natDegree ≤ 2*k
  dy : ∀ z∈D.roots, y z^2=(X^(2*g+1)+C c : K[X]).eval z
  adeg : (D*A).natDegree ≤ k
  bdeg : (D*B).natDegree ≤ k-(g+1)
  aunit : ∀ i, ‖(D*A).coeff i‖ ≤ 1
  bunit : ∀ i, ‖(D*B).coeff i‖ ≤ 1
  unit : (∃ i,(D*A).coeff i=1) ∨ (∃ i,(D*B).coeff i=1)
namespace NormalizedGraphSection
variable {g k : ℕ} {c : K}
noncomputable def n (s : NormalizedGraphSection g k c) : K[X] :=
  s.A^2-s.B^2*(X^(2*g+1)+C c)
noncomputable def value (s : NormalizedGraphSection g k c) (a b : K) : K :=
  (s.D*s.A).eval a+(s.D*s.B).eval a*b
noncomputable def reciprocal (s : NormalizedGraphSection g k c) (a b : K) : K :=
  ((s.D*s.A).reflect k).eval a⁻¹+((s.D*s.B).reflect (k-(g+1))).eval a⁻¹*((a⁻¹)^(g+1)*b)
noncomputable def point (s : NormalizedGraphSection g k c) :
    Option (K ⊕ (K × Bool)) → Option (K × K)
  | some (Sum.inl z) => some (z,-(s.A.eval z/s.B.eval z))
  | t => fullPencilPoint 0 s.y t
noncomputable def graph (s : NormalizedGraphSection g k c) (a b : K) : ℝ :=
  ((cappedFullSupport s.D s.n (2*k-(2*s.D.natDegree+s.n.natDegree))).map
    (fun t => (s.point t).elim (graphDistanceToInfinity g a b)
      (fun P => localProjectiveGraphDistance g a b P.1 P.2))).prod
theorem graph_eq (s : NormalizedGraphSection g k c) (a b : K) (W : K[X])
    (hw : ∀ z : K,s.n.eval z=0 → s.B.eval z≠0 ∧ W.eval z=s.A.eval z/s.B.eval z) :
    ((cappedFullSupport s.D s.n (2*k-(2*s.D.natDegree+s.n.natDegree))).map
    (fun t => (fullPencilPoint W s.y t).elim (graphDistanceToInfinity g a b)
      (fun P => localProjectiveGraphDistance g a b P.1 P.2))).prod = s.graph a b := by
  unfold graph
  congr 1
  apply Multiset.map_congr rfl
  intro t ht
  cases t with
  | none => rfl
  | some t =>
    cases t with
    | inr u => rcases u with ⟨z,_ | _⟩ <;> rfl
    | inl z =>
      have hz : z ∈ s.n.roots := by
        simpa [cappedFullSupport, Multiset.mem_replicate] using ht
      rw [show fullPencilPoint W s.y (some (Sum.inl z)) = s.point (some (Sum.inl z)) by
        simp only [fullPencilPoint,point,(hw z ((mem_roots s.n_ne).mp hz)).2]]
theorem reciprocal_mul (s : NormalizedGraphSection g k c) (hk : g+1≤k) (a b : K) (ha : a≠0) :
    s.reciprocal a b*a^k=s.value a b := by
  simpa only [reciprocal,value,mul_comm b ((a⁻¹)^(g+1))] using
    even_pole_section_reciprocal_eval g k hk (s.D*s.A) (s.D*s.B)
      s.adeg s.bdeg a b ha
theorem signed_of_reciprocal (s₁ s₀ : NormalizedGraphSection g k c) (hk : g+1≤k)
    (a b σ₁ σ₀ h : K) (ha : a≠0) (hv₁ : s₁.value a b≠0) (hv₀ : s₀.value a b≠0)
    (hσ₁ : σ₁≠0) (hσ₀ : σ₀≠0) (hh : h≠0) (he : s₁.value a b*σ₁=h*s₀.value a b*σ₀)
    (S E₁ E₀ : ℝ)
    (hb₁ : |Real.log (s₁.graph a b)-Real.log ‖s₁.reciprocal a b‖-Real.log S|≤E₁)
    (hb₀ : |Real.log (s₀.graph a b)-Real.log ‖s₀.reciprocal a b‖-Real.log S|≤E₀) :
    |(-Real.log (s₁.graph a b)+Real.log (s₀.graph a b))-
       (-Real.log ‖h‖+Real.log ‖σ₁‖-Real.log ‖σ₀‖)|≤E₁+E₀ := by
  apply signed_local_graph_error_of_field_ratio _ _ S E₁ E₀ _ _ σ₁ σ₀ h
    (fun hz => hv₁ (by rw [←s₁.reciprocal_mul hk a b ha,hz,zero_mul]))
    (fun hz => hv₀ (by rw [←s₀.reciprocal_mul hk a b ha,hz,zero_mul])) hσ₁ hσ₀ hh ?_ hb₁ hb₀
  exact reflected_section_value_ratio g k hk _ _ _ _ s₁.adeg s₁.bdeg s₀.adeg s₀.bdeg
    a b σ₁ σ₀ h ha he
open scoped Padic
theorem arch_signed_full_section (g k : ℕ) (hg : 0<g) (hk : g+1≤k) (c : ℚ) (hc : c≠0) :
    ∃ E : ℝ, 0≤E ∧
    ∀ (a b σ₁ σ₀ h : ℂ) (s₁ s₀ : NormalizedGraphSection g k (c:ℂ)),
    b^2=a^(2*g+1)+(c:ℂ) → σ₁≠0 → σ₀≠0 → h≠0 →
    s₁.value a b≠0 → s₀.value a b≠0 → s₁.value a b*σ₁=h*s₀.value a b*σ₀ →
    |(-Real.log (s₁.graph a b)+Real.log (s₀.graph a b))-
       (-Real.log ‖h‖+Real.log ‖σ₁‖-Real.log ‖σ₀‖)|≤E := by
  obtain ⟨EA,hT,hEA,hA⟩ := arch_affine_full_section_shared_cutoff g k hg c hc
  obtain ⟨ER,_,hER,hR⟩ := arch_reciprocal_full_section_shared_cutoff g k hg c hc
  let T := sharedArchSectionCutoff g c hc
  change 1≤T at hT
  refine ⟨2*max EA ER,by positivity,?_⟩
  intro a b σ₁ σ₀ h s₁ s₀ hab hσ₁ hσ₀ hh hv₁ hv₀ he
  by_cases ha : ‖a‖≤T
  · obtain ⟨W₁,_,hw₁,hb₁⟩ := hA a b s₁.D s₁.A s₁.B s₁.y ha hab s₁.d_ne s₁.b_ne s₁.cop
      s₁.n_ne s₁.cap s₁.dy s₁.adeg s₁.bdeg s₁.aunit s₁.bunit s₁.unit hv₁
    dsimp only at hb₁
    have hg₁ := s₁.graph_eq a b W₁ hw₁
    unfold n at hg₁
    rw [hg₁] at hb₁
    obtain ⟨W₀,_,hw₀,hb₀⟩ := hA a b s₀.D s₀.A s₀.B s₀.y ha hab s₀.d_ne s₀.b_ne s₀.cop
      s₀.n_ne s₀.cap s₀.dy s₀.adeg s₀.bdeg s₀.aunit s₀.bunit s₀.unit hv₀
    dsimp only at hb₀
    have hg₀ := s₀.graph_eq a b W₀ hw₀
    unfold n at hg₀
    rw [hg₀] at hb₀
    have hbound := signed_local_graph_error_of_field_ratio (s₁.graph a b) (s₀.graph a b)
      1 EA EA (s₁.value a b) (s₀.value a b) σ₁ σ₀ h hv₁ hv₀ hσ₁ hσ₀ hh he
      (by simpa only [value,Real.log_one,sub_zero] using hb₁)
      (by simpa only [value,Real.log_one,sub_zero] using hb₀)
    exact hbound.trans (by linarith [le_max_left EA ER])
  · have ha' : T<‖a‖ := lt_of_not_ge ha
    have ha₀ : a≠0 := fun hz => by rw [hz,norm_zero] at ha'; linarith only [ha',hT]
    obtain ⟨W₁,_,hw₁,hb₁⟩ := hR a b s₁.D s₁.A s₁.B s₁.y hk ha' hab s₁.d_ne s₁.b_ne s₁.cop
      s₁.n_ne s₁.cap s₁.dy s₁.adeg s₁.bdeg s₁.aunit s₁.bunit s₁.unit hv₁
    dsimp only at hb₁
    have hg₁ := s₁.graph_eq a b W₁ hw₁
    unfold n at hg₁
    rw [hg₁] at hb₁
    obtain ⟨W₀,_,hw₀,hb₀⟩ := hR a b s₀.D s₀.A s₀.B s₀.y hk ha' hab s₀.d_ne s₀.b_ne s₀.cop
      s₀.n_ne s₀.cap s₀.dy s₀.adeg s₀.bdeg s₀.aunit s₀.bunit s₀.unit hv₀
    dsimp only at hb₀
    have hg₀ := s₀.graph_eq a b W₀ hw₀
    unfold n at hg₀
    rw [hg₀] at hb₀
    have hbound := signed_of_reciprocal s₁ s₀ hk a b σ₁ σ₀ h ha₀ hv₁ hv₀ hσ₁ hσ₀ hh he (‖(c:ℂ)‖^k) _ _ hb₁ hb₀
    exact hbound.trans (by linarith [le_max_right EA ER])
theorem finite_signed_full_section (g k : ℕ) (hg : 0<g) (hk : g+1≤k) (c : ℚ) (hc : c≠0) (νQ : ℚ → ℝ) (hνQ : ∀ q,0≤νQ q) :
    ∃ E : ℝ, 0≤E ∧ ∀ (L : Type) [NormedField L] [CharZero L]
    (hL : ∀ q : ℚ,‖(q:L)‖=νQ q) (hna : IsNonarchimedean (norm : L → ℝ)), ‖(c:L)‖≤1 →
    ∀ (a b σ₁ σ₀ h : L) (s₁ s₀ : NormalizedGraphSection g k (c:L)),
    b^2=a^(2*g+1)+(c:L) → σ₁≠0 → σ₀≠0 → h≠0 →
    s₁.value a b≠0 → s₀.value a b≠0 → s₁.value a b*σ₁=h*s₀.value a b*σ₀ →
    s₁.D.Splits → s₀.D.Splits → s₁.n.Splits → s₀.n.Splits →
    |(-Real.log (s₁.graph a b)+Real.log (s₀.graph a b))-
       (-Real.log ‖h‖+Real.log ‖σ₁‖-Real.log ‖σ₀‖)|≤E := by
  obtain ⟨EA,hEA,hA'⟩ := finite_affine_full_section_actual g k hg c hc νQ hνQ
  obtain ⟨ER,hER,hR'⟩ := finite_reciprocal_full_section_actual g k hg c hc νQ hνQ
  refine ⟨2*((2*(k:ℝ))*|Real.log (νQ c)|+max EA ER),by positivity,?_⟩
  intro L _ _ hL hna hcL
  have hA := hA' L hL hna
  have hR := hR' L hL hna
  intro a b σ₁ σ₀ h s₁ s₀ hab hσ₁ hσ₀ hh hv₁ hv₀ he hd₁ hd₀ hn₁ hn₀
  by_cases ha : ‖a‖≤1
  · obtain ⟨W₁,_,hw₁,hb₁⟩ := hA a b s₁.D s₁.A s₁.B s₁.y hcL ha hab s₁.d_ne s₁.b_ne s₁.cop
      s₁.n_ne hd₁ hn₁ s₁.cap s₁.dy s₁.adeg s₁.bdeg s₁.aunit s₁.bunit s₁.unit hv₁
    dsimp only at hb₁
    have hg₁ := s₁.graph_eq a b W₁ hw₁
    unfold n at hg₁
    rw [hg₁] at hb₁
    obtain ⟨W₀,_,hw₀,hb₀⟩ := hA a b s₀.D s₀.A s₀.B s₀.y hcL ha hab s₀.d_ne s₀.b_ne s₀.cop
      s₀.n_ne hd₀ hn₀ s₀.cap s₀.dy s₀.adeg s₀.bdeg s₀.aunit s₀.bunit s₀.unit hv₀
    dsimp only at hb₀
    have hg₀ := s₀.graph_eq a b W₀ hw₀
    unfold n at hg₀
    rw [hg₀] at hb₀
    have hbound := signed_local_graph_error_of_field_ratio (s₁.graph a b) (s₀.graph a b)
      1 (2*(k:ℝ)*|Real.log ‖(c:L)‖|+EA) (2*(k:ℝ)*|Real.log ‖(c:L)‖|+EA) (s₁.value a b) (s₀.value a b) σ₁ σ₀ h hv₁ hv₀ hσ₁ hσ₀ hh he
      (by simpa only [value,Real.log_one,sub_zero] using hb₁)
      (by simpa only [value,Real.log_one,sub_zero] using hb₀)
    rw [hL c] at hbound
    exact hbound.trans (by linarith [le_max_left EA ER])
  · have ha' : 1<‖a‖ := lt_of_not_ge ha
    have ha₀ : a≠0 := fun hz => by rw [hz,norm_zero] at ha'; linarith
    obtain ⟨W₁,_,hw₁,hb₁⟩ := hR a b s₁.D s₁.A s₁.B s₁.y hcL hk ha' hab s₁.d_ne s₁.b_ne s₁.cop
      s₁.n_ne hd₁ hn₁ s₁.cap s₁.dy s₁.adeg s₁.bdeg s₁.aunit s₁.bunit s₁.unit hv₁
    dsimp only at hb₁
    have hg₁ := s₁.graph_eq a b W₁ hw₁
    unfold n at hg₁
    rw [hg₁] at hb₁
    obtain ⟨W₀,_,hw₀,hb₀⟩ := hR a b s₀.D s₀.A s₀.B s₀.y hcL hk ha' hab s₀.d_ne s₀.b_ne s₀.cop
      s₀.n_ne hd₀ hn₀ s₀.cap s₀.dy s₀.adeg s₀.bdeg s₀.aunit s₀.bunit s₀.unit hv₀
    dsimp only at hb₀
    have hg₀ := s₀.graph_eq a b W₀ hw₀
    unfold n at hg₀
    rw [hg₀] at hb₀
    have hbound := signed_of_reciprocal s₁ s₀ hk a b σ₁ σ₀ h ha₀ hv₁ hv₀ hσ₁ hσ₀ hh he (‖(c:L)‖^k) _ _ hb₁ hb₀
    rw [hL c] at hbound
    exact hbound.trans (by linarith [le_max_right EA ER])
theorem good_signed_full_section (p : ℕ) [Fact (Nat.Prime p)] (g k : ℕ) (hg : 0<g) (hk : g+1≤k) (c : PadicAlgCl p)
    (hc : ‖c‖=1) (h₂ : ‖(2:PadicAlgCl p)‖=1) (hd : ‖((2*g+1:ℕ):PadicAlgCl p)‖=1) :
    ∀ (a b σ₁ σ₀ h : PadicAlgCl p) (s₁ s₀ : NormalizedGraphSection g k c),
    b^2=a^(2*g+1)+c → σ₁≠0 → σ₀≠0 → h≠0 →
    s₁.value a b≠0 → s₀.value a b≠0 → s₁.value a b*σ₁=h*s₀.value a b*σ₀ →
    s₁.D.Splits → s₀.D.Splits → s₁.n.Splits → s₀.n.Splits →
    |(-Real.log (s₁.graph a b)+Real.log (s₀.graph a b))-
       (-Real.log ‖h‖+Real.log ‖σ₁‖-Real.log ‖σ₀‖)|≤0 := by
  intro a b σ₁ σ₀ h s₁ s₀ hab hσ₁ hσ₀ hh hv₁ hv₀ he hd₁ hd₀ hn₁ hn₀
  by_cases ha : ‖a‖≤1
  · obtain ⟨W₁,_,hw₁,hb₁⟩ := good_affine_full_section_actual p g k hg c hc h₂ hd a b s₁.D s₁.A s₁.B s₁.y ha hab s₁.d_ne s₁.b_ne s₁.cop
      s₁.n_ne hd₁ hn₁ s₁.cap s₁.dy s₁.adeg s₁.bdeg s₁.aunit s₁.bunit s₁.unit hv₁
    dsimp only at hb₁
    have hg₁ := s₁.graph_eq a b W₁ hw₁
    unfold n at hg₁
    rw [hg₁] at hb₁
    obtain ⟨W₀,_,hw₀,hb₀⟩ := good_affine_full_section_actual p g k hg c hc h₂ hd a b s₀.D s₀.A s₀.B s₀.y ha hab s₀.d_ne s₀.b_ne s₀.cop
      s₀.n_ne hd₀ hn₀ s₀.cap s₀.dy s₀.adeg s₀.bdeg s₀.aunit s₀.bunit s₀.unit hv₀
    dsimp only at hb₀
    have hg₀ := s₀.graph_eq a b W₀ hw₀
    unfold n at hg₀
    rw [hg₀] at hb₀
    have hbound := signed_local_graph_error_of_field_ratio (s₁.graph a b) (s₀.graph a b)
      1 0 0 (s₁.value a b) (s₀.value a b) σ₁ σ₀ h hv₁ hv₀ hσ₁ hσ₀ hh he
      (by simpa only [value,Real.log_one,sub_zero] using hb₁)
      (by simpa only [value,Real.log_one,sub_zero] using hb₀)
    simpa using hbound
  · have ha' : 1<‖a‖ := lt_of_not_ge ha
    have ha₀ : a≠0 := fun hz => by rw [hz,norm_zero] at ha'; linarith
    obtain ⟨W₁,_,hw₁,hb₁⟩ := good_reciprocal_full_section_actual p g k hg c hc h₂ hd a b s₁.D s₁.A s₁.B s₁.y hk ha' hab s₁.d_ne s₁.b_ne s₁.cop
      s₁.n_ne hd₁ hn₁ s₁.cap s₁.dy s₁.adeg s₁.bdeg s₁.aunit s₁.bunit s₁.unit hv₁
    dsimp only at hb₁
    have hg₁ := s₁.graph_eq a b W₁ hw₁
    unfold n at hg₁
    rw [hg₁] at hb₁
    obtain ⟨W₀,_,hw₀,hb₀⟩ := good_reciprocal_full_section_actual p g k hg c hc h₂ hd a b s₀.D s₀.A s₀.B s₀.y hk ha' hab s₀.d_ne s₀.b_ne s₀.cop
      s₀.n_ne hd₀ hn₀ s₀.cap s₀.dy s₀.adeg s₀.bdeg s₀.aunit s₀.bunit s₀.unit hv₀
    dsimp only at hb₀
    have hg₀ := s₀.graph_eq a b W₀ hw₀
    unfold n at hg₀
    rw [hg₀] at hb₀
    have hbound := signed_of_reciprocal s₁ s₀ hk a b σ₁ σ₀ h ha₀ hv₁ hv₀ hσ₁ hσ₀ hh he (‖c‖^k) _ _ hb₁ hb₀
    simpa using hbound
end NormalizedGraphSection
end DotFaltIncidence
end

-- FaltFullSectionTaggedIdeal
section
open Polynomial
namespace DotFaltReciprocity
open DotFaltMumford DotFaltInvolution
variable {K : Type*} [Field K] [CharZero K]
theorem primitive_point_ideal_eq_content (f W : K[X]) (a : K) :
    splitMumfordPointIdeal (DotFaltOverlap.y f) W a=contentPointIdeal f a (-W.eval a) := by
  unfold splitMumfordPointIdeal splitPrimitiveIdeal contentPointIdeal
  rw [Ideal.span_insert]
  congr 2
  · apply congrArg (fun z : DotFaltOverlap.A f => ({z} : Set (DotFaltOverlap.A f)))
    change AdjoinRoot.of (X^2-C f : (K[X])[X]) (X-C a)=_
    rw [map_sub]
    rfl
  · apply congrArg (fun z : DotFaltOverlap.A f => ({z} : Set (DotFaltOverlap.A f)))
    change DotFaltOverlap.y f + DotFaltOverlap.k f (W.eval a)=_
    rw [map_neg,sub_neg_eq_add]
theorem full_section_ideal_eq_tag_product (f D A B : K[X])
    (hy : K → K) (e : ℕ)
    (hD : D≠0) (hA : IsCoprime A B)
    (hN : A^2-B^2*f≠0) (hDs : D.Splits) (hNs : (A^2-B^2*f).Splits)
    (hs : ∀ z : K,f.eval z=0 → f.derivative.eval z≠0)
    (hdy : ∀ z∈D.roots,(hy z)^2=f.eval z) :
    let N := A^2-B^2*f
    let i := AdjoinRoot.of (X^2-C f : (K[X])[X])
    ∃ W : K[X], (∀ z,N.eval z=0 → B.eval z≠0 ∧ W.eval z=A.eval z/B.eval z) ∧
      Ideal.span ({i (D*A)+i (D*B)*DotFaltOverlap.y f} : Set (DotFaltOverlap.A f)) =
      ((cappedFullSupport D N e).map (fun t =>
        (fullPencilPoint W hy t).elim (1 : Ideal (DotFaltOverlap.A f))
          (fun p => contentPointIdeal f p.1 p.2))).prod := by
  intro N i
  obtain ⟨W,hW,hprim⟩ := principal_primitive_ideal_root_factorization A B f hA hN hNs hs
  change Ideal.span ({i A+i B*DotFaltOverlap.y f} : Set (DotFaltOverlap.A f)) =
    (N.roots.map (splitMumfordPointIdeal (DotFaltOverlap.y f) W)).prod at hprim
  refine ⟨W,hW,?_⟩
  rw [affine_extract_content,affine_split_content_span f D hD hDs hy hdy (fun z _ => hs z),hprim]
  simp only [cappedFullSupport,Multiset.map_add,Multiset.prod_add,Multiset.map_map,
    Function.comp_apply,fullPencilPoint,Option.elim,Multiset.map_replicate,
    Multiset.prod_replicate,one_pow,mul_one]
  rw [Multiset.prod_map_mul]
  simp only [primitive_point_ideal_eq_content]
  ac_rfl
end DotFaltReciprocity
end

-- FaltAffineSplitBaseMap
section
open Polynomial
namespace DotFaltMumford
open DotFaltAffineIntegral
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
variable {K : Type*} [Field K] [CharZero K]
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def affineSplitBaseMap (hc : c≠0) : (CurveAffineIntegers g c) →+* (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K)))) :=
  (AdjoinRoot.map (Polynomial.mapRingHom (Rat.castHom K)) (DotFaltAffine.equation (2*g+1) c)
    (X^2-C (((X:K[X])^(2*g+1)+C (c:K)))) (by
      rw [DotFaltAffine.equation,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
      change X^2-C (((X:K[X])^(2*g+1)+C (c:K))) ∣ X^2-C (((((X:ℚ[X])^(2*g+1)+C c))).map (Rat.castHom K))
      simpa only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,show (Rat.castHom K) c=(c:K) from rfl] using
        (dvd_rfl : (X^2-C (((X:K[X])^(2*g+1)+C (c:K))) : (K[X])[X]) ∣ X^2-C (((X:K[X])^(2*g+1)+C (c:K)))))).comp (coordIntegralEquiv (2*g+1) c hc).symm.toRingHom
set_option synthInstance.maxHeartbeats 200000 in
theorem affine_split_map_coeff (hc : c≠0) (A : ℚ[X]) :
    affineSplitBaseMap (K:=K) g c hc (algebraMap ℚ[X] (CurveAffineIntegers g c) A)=
      AdjoinRoot.of (X^2-C (((X:K[X])^(2*g+1)+C (c:K)))) (A.map (Rat.castHom K)) := by
  have h : coordIntegralEquiv (2*g+1) c hc (AdjoinRoot.of (DotFaltAffine.equation (2*g+1) c) A)=
      algebraMap ℚ[X] (CurveAffineIntegers g c) A := coordToIntegral_coeff (2*g+1) c A
  rw [←h]
  simp [affineSplitBaseMap]
set_option synthInstance.maxHeartbeats 200000 in
theorem affine_split_map_ordinate (hc : c≠0) :
    affineSplitBaseMap (K:=K) g c hc (yA (2*g+1) c)=DotFaltOverlap.y (((X:K[X])^(2*g+1)+C (c:K))) := by
  have h : coordIntegralEquiv (2*g+1) c hc (DotFaltAffine.coordY (2*g+1) c)=
      yA (2*g+1) c := coordToIntegral_y (2*g+1) c
  rw [←h]
  simp [affineSplitBaseMap,DotFaltAffine.coordY,DotFaltOverlap.y]
set_option synthInstance.maxHeartbeats 200000 in
theorem affine_split_map_primitive (hc : c≠0) (P V : ℚ[X]) :
    (primitiveAffineIdeal g c P V).map (affineSplitBaseMap (K:=K) g c hc)=
    splitPrimitiveIdeal (DotFaltOverlap.y (((X:K[X])^(2*g+1)+C (c:K)))) (P.map (Rat.castHom K)) (V.map (Rat.castHom K)) := by
  unfold primitiveAffineIdeal splitPrimitiveIdeal
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  have hV : affineSplitBaseMap (K:=K) g c hc (algebraMap ℚ[X] (CurveAffineIntegers g c) V+yA (2*g+1) c) =
      DotFaltOverlap.y (((X:K[X])^(2*g+1)+C (c:K)))+algebraMap K[X] (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K)))) (V.map (Rat.castHom K)) := by
    rw [map_add,affine_split_map_coeff,affine_split_map_ordinate]
    exact add_comm _ _
  rw [affine_split_map_coeff,hV]
  rfl
set_option synthInstance.maxHeartbeats 200000 in
theorem affine_split_map_scalar (hc : c≠0) (P : ℚ[X]) :
    (Ideal.span ({algebraMap ℚ[X] (CurveAffineIntegers g c) P} : Set (CurveAffineIntegers g c))).map (affineSplitBaseMap (K:=K) g c hc)=
      Ideal.span ({AdjoinRoot.of (X^2-C (((X:K[X])^(2*g+1)+C (c:K)))) (P.map (Rat.castHom K))} : Set (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K))))) := by
  rw [Ideal.map_span,Set.image_singleton,affine_split_map_coeff]
end DotFaltMumford
end

-- FaltGeometricPointIdealKernel
section
open Polynomial
namespace DotFaltReciprocity
open DotFaltOverlap DotFaltInvolution
variable {K : Type*} [Field K]
theorem geometric_affine_normal_form (P : K[X]) (z : A P) :
    ∃ U V : K[X],z=AdjoinRoot.of _ U+AdjoinRoot.of _ V*y P := by
  let f : (K[X])[X] := X^2-C P
  have hm : f.Monic := monic_X_pow_sub_C _ (by decide : (2:ℕ)≠0)
  have hd : f.natDegree=2 := by simp [f,natDegree_X_pow_sub_C]
  let B := (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hd)
  have hB (k : Fin 2) : B k=(y P)^(k:ℕ) := by
    dsimp only [B]
    rw [Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
    rfl
  refine ⟨B.repr z 0,B.repr z 1,?_⟩
  simpa only [Fin.sum_univ_two,hB,Fin.val_zero,Fin.val_one,pow_zero,pow_one,
    Algebra.smul_def,AdjoinRoot.algebraMap_eq,mul_one] using (B.sum_repr z).symm
noncomputable def geometricPointEval (P : K[X]) (a b : K) (h : b^2=P.eval a) : A P →+* K :=
  mapChart P (RingHom.id K) a b (by simpa using h)
theorem geometric_point_eval_coeff (P : K[X]) (a b : K) (h : b^2=P.eval a) (U : K[X]) :
    geometricPointEval P a b h (AdjoinRoot.of (X^2-C P) U)=U.eval a := by
  simp only [geometricPointEval,mapChart,AdjoinRoot.lift_of,coe_eval₂RingHom,eval₂_id]
theorem geometric_point_ideal_kernel (P : K[X]) (a b : K) (h : b^2=P.eval a) :
    RingHom.ker (geometricPointEval P a b h)=contentPointIdeal P a b := by
  let I := contentPointIdeal P a b
  let i := AdjoinRoot.of (X^2-C P : (K[X])[X])
  let E := geometricPointEval P a b h
  have hx : x P-k P a ∈ I := (show Ideal.span {x P-k P a}≤I from le_sup_left) (Ideal.subset_span (by simp))
  have hy : y P-k P b ∈ I := (show Ideal.span {y P-k P b}≤I from le_sup_right) (Ideal.subset_span (by simp))
  have hEb : E (y P)=b := mapChart_y P _ _ _ _
  have hEa : E (x P)=a := mapChart_x P _ _ _ _
  have hEk (r : K) : E (k P r)=r := mapChart_k P _ _ _ _ r
  have hEi (U : K[X]) : E (i U)=U.eval a := geometric_point_eval_coeff P a b h U
  apply le_antisymm
  · intro z hz
    change E z=0 at hz
    obtain ⟨U,V,rfl⟩ := geometric_affine_normal_form P z
    let Q := U+V*C b
    have hQ : Q.eval a=0 := by
      rw [map_add,map_mul,hEi,hEi,hEb] at hz
      simpa only [Q,eval_add,eval_mul,eval_C] using hz
    obtain ⟨T,hT⟩ := dvd_iff_isRoot.mpr hQ
    have ht : i (X-C a)=x P-k P a := by rw [map_sub]; rfl
    have hQI : i Q∈I := by rw [hT,map_mul,ht]; exact I.mul_mem_right _ hx
    have hVI := I.mul_mem_left (i V) hy
    change i U+i V*y P∈I
    have hsum : i U+i V*y P=i Q+i V*(y P-k P b) := by
      simp only [Q,map_add,map_mul]
      change i U+i V*y P=i U+i V*k P b+i V*(y P-k P b)
      ring
    rw [hsum]
    exact I.add_mem hQI hVI
  · refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · change E (x P-k P a)=0
      rw [map_sub,hEa,hEk,sub_self]
    · change E (y P-k P b)=0
      rw [map_sub,hEb,hEk,sub_self]
theorem geometric_point_ideal_isMaximal (P : K[X]) (a b : K) (h : b^2=P.eval a) :
    (contentPointIdeal P a b).IsMaximal := by
  rw [←geometric_point_ideal_kernel P a b h]
  apply RingHom.ker_isMaximal_of_surjective
  intro x
  exact ⟨k P x,mapChart_k P _ _ _ _ x⟩
theorem geometric_point_ideal_ne_bot (P : K[X]) (a b : K) :
    contentPointIdeal P a b≠⊥ := by
  have hm : ((X: (K[X])[X])^2-C P).Monic := monic_X_pow_sub_C _ (by decide : (2:ℕ)≠0)
  have hd : ((X: (K[X])[X])^2-C P).degree≠0 := by rw [degree_eq_natDegree hm.ne_zero,natDegree_X_pow_sub_C]; norm_num
  have hi := AdjoinRoot.of.injective_of_degree_ne_zero hd
  have hx : x P-k P a≠0 := by
    rw [←show AdjoinRoot.of (X^2-C P : (K[X])[X]) (X-C a)=x P-k P a by rw [map_sub]; rfl]
    exact (map_ne_zero_iff _ hi).mpr (X_sub_C_ne_zero _)
  intro h
  apply hx
  apply Ideal.mem_bot.mp
  rw [←h]
  exact (show Ideal.span {x P-k P a}≤contentPointIdeal P a b from le_sup_left) (Ideal.subset_span (by simp))
end DotFaltReciprocity
end

-- FaltGeometricAffineDedekind
section
open Polynomial
namespace DotFaltGeometricIntegral
open DotFaltGenusInfinity DotFaltGenusSpanning
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
private noncomputable def equation (d : ℕ) (c : K) : K[X][X] := X^2-C ((X:K[X])^d+C c)
private abbrev Coord (d : ℕ) (c : K) := AdjoinRoot (equation d c)
private noncomputable def coordY (d : ℕ) (c : K) : Coord d c := AdjoinRoot.root (equation d c)
variable (d : ℕ) [Fact (Odd d)] (c : K)
abbrev F := FaltModel.Model d c
abbrev A := AffineIntegralRing d c
abbrev yy : F d c := AdjoinRoot.root (FaltModel.modelPolynomial d c)
theorem root_integral : IsIntegral K[X] (yy d c) := by
  let P : K[X] := X^d + C c
  refine ⟨(X : K[X][X])^2-C P,monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0),?_⟩
  change ((X : K[X][X])^2-C P).eval₂ (algebraMap K[X] (F d c)) (yy d c) = 0
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero,
    IsScalarTower.algebraMap_apply K[X] (RatFunc K) (F d c)]
  exact FaltModel.model_root_sq d c
def yA : A d c := ⟨yy d c,root_integral d c⟩
theorem yA_sq : yA d c ^ 2 = algebraMap K[X] (A d c) (X^d+C c) := by
  apply Subtype.ext
  change (yy d c)^2 = algebraMap K[X] (F d c) (X^d+C c)
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (F d c)]
  exact FaltModel.model_root_sq d c
def coordToIntegral : Coord d c →+* A d c :=
  AdjoinRoot.lift (algebraMap K[X] (A d c)) (yA d c) (by
    change ((X : K[X][X])^2 - C (X^d+C c)).eval₂
      (algebraMap K[X] (A d c)) (yA d c) = 0
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero]
    exact yA_sq d c)
@[simp] theorem coordToIntegral_coeff (f : K[X]) :
    coordToIntegral d c (AdjoinRoot.of (equation d c) f) = algebraMap K[X] (A d c) f :=
  AdjoinRoot.lift_of _
@[simp] theorem coordToIntegral_y :
    coordToIntegral d c (coordY d c) = yA d c := by
  rw [coordToIntegral,coordY,AdjoinRoot.lift_root]
theorem coord_normal_form (z : Coord d c) : ∃ a b : K[X],
    z = AdjoinRoot.of (equation d c) a +
      AdjoinRoot.of (equation d c) b * coordY d c := by
  have hm : (equation d c).Monic := monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)
  have hdeg : (equation d c).natDegree = 2 := by rw [equation,natDegree_X_pow_sub_C]
  let B := (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hdeg)
  have hB (k : Fin 2) : B k = (coordY d c)^(k : ℕ) := by
    dsimp only [B]
    rw [Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
    rfl
  refine ⟨B.repr z 0,B.repr z 1,?_⟩
  simpa only [Fin.sum_univ_two,hB,Fin.val_zero,Fin.val_one,pow_zero,pow_one,Algebra.smul_def,AdjoinRoot.algebraMap_eq,mul_one]
    using (B.sum_repr z).symm
theorem model_coefficients_zero (a b : RatFunc K)
    (h : algebraMap (RatFunc K) (F d c) a +
      algebraMap (RatFunc K) (F d c) b * yy d c = 0) : a = 0 ∧ b = 0 := by
  let B := modelBasis d c
  have h0 : B 0 = 1 := by
    simpa only [B,Fin.val_zero,pow_zero] using modelBasis_apply d c (0 : Fin 2)
  have h1 : B 1 = yy d c := by
    simpa only [B,Fin.val_one,pow_one] using modelBasis_apply d c (1 : Fin 2)
  have he : a • B 0 + b • B 1 = 0 := by
    rw [h0,h1,Algebra.smul_def,Algebra.smul_def,mul_one]
    exact h
  have he' := congrArg B.repr he
  simp only [map_add,map_smul,map_zero,Module.Basis.repr_self] at he'
  constructor
  · have hz := congrArg (fun f : Fin 2 →₀ RatFunc K => f 0) he'
    simpa using hz
  · have hz := congrArg (fun f : Fin 2 →₀ RatFunc K => f 1) he'
    simpa using hz
theorem coordToIntegral_injective : Function.Injective (coordToIntegral d c) := by
  apply (injective_iff_map_eq_zero (coordToIntegral d c)).mpr
  intro z hz
  obtain ⟨a,b,h⟩ := coord_normal_form d c z
  rw [h,map_add,map_mul,coordToIntegral_coeff,coordToIntegral_coeff,coordToIntegral_y] at hz
  have he := congrArg (fun r : A d c => (r : F d c)) hz
  change algebraMap K[X] (F d c) a + algebraMap K[X] (F d c) b * yy d c = 0 at he
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (F d c),
    IsScalarTower.algebraMap_apply K[X] (RatFunc K) (F d c)] at he
  obtain ⟨ha,hb⟩ := model_coefficients_zero d c _ _ he
  have hza : a = 0 := IsFractionRing.injective K[X] (RatFunc K)
    (by simpa only [map_zero] using ha)
  have hzb : b = 0 := IsFractionRing.injective K[X] (RatFunc K)
    (by simpa only [map_zero] using hb)
  rw [h,hza,hzb,map_zero,zero_mul,zero_add]
theorem coordToIntegral_surjective (hc : c ≠ 0) : Function.Surjective (coordToIntegral d c) := by
  intro z
  let F₀ := F d c
  let i : RatFunc K →+* F₀ := algebraMap _ _
  let σ := modelConj d c
  let y := yy d c
  have hcomp : (algebraMap K[X] F₀).comp (RingHom.id K[X]) =
      σ.toRingHom.comp (algebraMap K[X] F₀) := by
    apply RingHom.ext
    intro a
    change algebraMap K[X] F₀ a = σ (algebraMap K[X] F₀ a)
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) F₀,σ.commutes]
  have hConj : IsIntegral K[X] (σ (z : F₀)) :=
    IsIntegral.map_of_comp_eq (RingHom.id K[X]) σ.toRingHom hcomp z.property
  obtain ⟨a,b,hz⟩ := model_normal_form d c (z : F₀)
  have hInt' : IsIntegral K[X] (i a+i b*y) := hz ▸ z.property
  have hConj' : IsIntegral K[X] (i a-i b*y) := by
    rw [hz] at hConj
    simpa only [map_add,map_mul,AlgHom.commutes,σ,modelConj_root,mul_neg,sub_eq_add_neg] using hConj
  let P : K[X] := X^d+C c
  have hy : y^2 = algebraMap K[X] F₀ P := by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) F₀]
    exact FaltModel.model_root_sq d c
  have hd0 : 0 < d := by obtain ⟨m,hm⟩ := (Fact.out : Odd d); omega
  haveI : CharZero F₀ := charZero_of_injective_algebraMap (algebraMap K F₀).injective
  obtain ⟨⟨B,hB⟩,⟨C,hC⟩⟩ := DotFaltPolynomial.coefficients_polynomial_of_integral_pair P
    (DotFaltPolynomial.affine_squarefree d c hd0 hc) a b y hy hInt' hConj'
  refine ⟨AdjoinRoot.of (equation d c) B+AdjoinRoot.of (equation d c) C*coordY d c,?_⟩
  rw [map_add,map_mul,coordToIntegral_coeff,coordToIntegral_coeff,coordToIntegral_y]
  apply Subtype.ext
  change algebraMap K[X] F₀ B+algebraMap K[X] F₀ C*y = (z : F₀)
  rw [hz,IsScalarTower.algebraMap_apply K[X] (RatFunc K) F₀,
    IsScalarTower.algebraMap_apply K[X] (RatFunc K) F₀,hB,hC]
def coordIntegralEquiv (hc : c ≠ 0) : Coord d c ≃+* A d c :=
  RingEquiv.ofBijective (coordToIntegral d c)
    ⟨coordToIntegral_injective d c,coordToIntegral_surjective d c hc⟩
theorem geometric_affine_dedekind (hc : c ≠ 0) :
    IsDedekindDomain (DotFaltOverlap.A ((X:K[X])^d+C c)) := by
  change IsDedekindDomain (Coord d c)
  let e := coordIntegralEquiv d c hc
  letI : IsDedekindDomain (A d c) := model_affine_dedekind d c
  letI : IsDomain (Coord d c) := e.isDomain_iff.mpr inferInstance
  letI : IsNoetherianRing (Coord d c) := isNoetherianRing_of_ringEquiv _ e.symm
  letI : Ring.DimensionLEOne (Coord d c) := Ring.DimensionLEOne.of_ringEquiv e
  letI : IsIntegrallyClosed (Coord d c) := IsIntegrallyClosed.of_equiv e.symm
  exact (isDedekindDomain_iff (Coord d c) (FractionRing (Coord d c))).2
    ⟨inferInstance,inferInstance,inferInstance,(isIntegrallyClosed_iff _).mp inferInstance⟩
end
end DotFaltGeometricIntegral
end

-- FaltSplitPrimeIdealFactors
section
open Polynomial
namespace DotFaltMumford
open DotFaltReciprocity DotFaltInvolution
variable {K : Type*} [Field K] [CharZero K]
theorem split_separable_primitive_ideal (f P V : K[X]) (hP : P.Separable)
    (hS : P.Splits) (hD : P∣f-V^2) :
    splitPrimitiveIdeal (DotFaltOverlap.y f) P V =
      (P.roots.map (fun a => contentPointIdeal f a (-V.eval a))).prod := by
  classical
  let Q : K[X] := (P.roots.map (fun a => X-C a)).prod
  have hQ : Q∣P := hS.eq_prod_roots ▸ dvd_mul_left _ _
  have hp : P≠0 := hP.ne_zero
  let i := algebraMap K[X] (DotFaltOverlap.A f)
  have he : i P=i (C P.leadingCoeff)*i Q := (congrArg i hS.eq_prod_roots).trans (map_mul _ _ _)
  have hu : IsUnit (i (C P.leadingCoeff)) :=
    (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp))).map i
  have hs : splitPrimitiveIdeal (DotFaltOverlap.y f) P V =
      splitPrimitiveIdeal (DotFaltOverlap.y f) Q V := by
    unfold splitPrimitiveIdeal
    change Ideal.span {i P,DotFaltOverlap.y f+i V}=Ideal.span {i Q,DotFaltOverlap.y f+i V}
    rw [Ideal.span_insert,Ideal.span_insert,he,Ideal.span_singleton_mul_left_unit hu]
  have hy : (DotFaltOverlap.y f)^2=i f := by
    have hh := AdjoinRoot.eval₂_root (X^2-C f : (K[X])[X])
    simpa only [i,AdjoinRoot.algebraMap_eq,DotFaltOverlap.y,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero] using hh
  rw [hs]
  have hh := splitPrimitiveIdeal_root_multiset_allow_branch (DotFaltOverlap.y f) f V P.roots hy
    two_ne_zero (hQ.trans hD) (fun a ha => False.elim
      (not_lt_of_ge (Multiset.nodup_iff_count_le_one.mp (nodup_roots hP) a) ha))
  change splitPrimitiveIdeal (DotFaltOverlap.y f) Q V = _ at hh
  rw [hh]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  exact primitive_point_ideal_eq_content f V a
theorem split_separable_primitive_point_lies_on_curve (f P V : K[X])
    (hP : P≠0) (hD : P∣f-V^2) {a : K} (ha : a∈P.roots) :
    (-V.eval a)^2=f.eval a := by
  obtain ⟨Q,hQ⟩ := hD
  have h := congrArg (eval a) hQ
  rw [eval_sub,eval_pow,eval_mul,(mem_roots hP).mp ha,zero_mul,sub_eq_zero] at h
  simpa only [neg_sq] using h.symm
theorem affine_odd_curve_simple_branch (d : ℕ) (c a : K) (hd : d≠0) (hc : c≠0)
    (h : (X^d+C c : K[X]).eval a=0) :
    ((X^d+C c : K[X]).derivative).eval a≠0 := by
  have ha : a≠0 := by
    intro ha
    simpa only [ha,eval_add,eval_pow,eval_X,eval_C,zero_pow hd,zero_add] using hc
      (by simpa only [ha,eval_add,eval_pow,eval_X,eval_C,zero_pow hd,zero_add] using h)
  rw [derivative_add,derivative_C,add_zero,derivative_X_pow,eval_mul,eval_pow,eval_X,eval_C]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hd) (pow_ne_zero _ ha)
end DotFaltMumford
end

-- FaltFullSectionGeometricMultiplicities
section
open Polynomial UniqueFactorizationMonoid
namespace DotFaltReciprocity
open DotFaltMumford DotFaltInvolution
variable {K : Type*} [Field K] [CharZero K]
variable (f : K[X]) [IsDedekindDomain (DotFaltOverlap.A f)]
theorem prime_geometric_point_ideal (a b : K) (h : b^2=f.eval a) :
    Prime (contentPointIdeal f a b) :=
  (Ideal.isPrime_iff_bot_or_prime.mp (geometric_point_ideal_isMaximal f a b h).isPrime).resolve_left
    (geometric_point_ideal_ne_bot f a b)
theorem full_section_normalizedFactors_exact (D A B : K[X])
    (y : K → K) (hD : D≠0) (hA : IsCoprime A B)
    (hN : A^2-B^2*f≠0) (hDs : D.Splits) (hNs : (A^2-B^2*f).Splits)
    (hs : ∀ z : K,f.eval z=0 → f.derivative.eval z≠0)
    (hdy : ∀ z∈D.roots,(y z)^2=f.eval z) :
    let N := A^2-B^2*f
    let i := AdjoinRoot.of (X^2-C f : (K[X])[X])
    ∃ W : K[X], (∀ z,N.eval z=0 → B.eval z≠0 ∧ W.eval z=A.eval z/B.eval z) ∧
      normalizedFactors (Ideal.span ({i (D*A)+i (D*B)*DotFaltOverlap.y f} : Set (DotFaltOverlap.A f))) =
      (N.roots.map (fun a => contentPointIdeal f a (-W.eval a)))+
      (D.roots.map (fun a => contentPointIdeal f a (y a)))+
      (D.roots.map (fun a => contentPointIdeal f a (-y a))) := by
  intro N i
  obtain ⟨W,hW,hF⟩ := full_section_ideal_eq_tag_product f D A B y 0 hD hA hN hDs hNs hs hdy
  refine ⟨W,hW,?_⟩
  rw [hF]
  simp only [cappedFullSupport,Multiset.replicate_zero,add_zero,Multiset.map_add,Multiset.map_map,
    Function.comp_apply,fullPencilPoint,Option.elim]
  rw [normalizedFactors_prod_of_prime]
  · dsimp only [N]
    ac_rfl
  · intro J hJ
    simp only [Multiset.mem_add,Multiset.mem_map] at hJ
    rcases hJ with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
    · have hw := hW z ((mem_roots hN).mp hz)
      have hN0 : (A^2-B^2*f).eval z=0 := (mem_roots hN).mp hz
      simp only [eval_sub,eval_pow,eval_mul,sub_eq_zero] at hN0
      apply prime_geometric_point_ideal
      rw [neg_sq,hw.2,div_pow,div_eq_iff (pow_ne_zero _ hw.1)]
      simpa only [mul_comm] using hN0
    · exact prime_geometric_point_ideal f z _ (hdy z hz)
    · exact prime_geometric_point_ideal f z _ (by simpa only [neg_sq] using hdy z hz)
end DotFaltReciprocity
end

-- FaltIdealMapPrimeMultiplicity
section
open UniqueFactorizationMonoid
namespace DotFaltReciprocity
variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
theorem normalizedFactors_ideal_map_expand
    (j : R →+* S) (I : Ideal R) (hI : I≠⊥)
    (M : Ideal R → Multiset (Ideal S))
    (hP : ∀ P∈normalizedFactors I, P.map j=(M P).prod)
    (hM : ∀ P∈normalizedFactors I,∀ Q∈M P,Prime Q) :
    normalizedFactors (I.map j)=(normalizedFactors I).bind M := by
  have hprod (T : Multiset (Ideal R))
      (he : ∀ P∈T,P.map j=(M P).prod) : T.prod.map j=(T.bind M).prod := by
    induction T using Multiset.induction_on with
    | empty => simp [Ideal.one_eq_top,Ideal.map_top]
    | cons P T ih =>
      rw [Multiset.prod_cons,Multiset.cons_bind,Multiset.prod_add,Ideal.map_mul,
        he P (Multiset.mem_cons_self _ _),ih (fun Q h => he Q (Multiset.mem_cons_of_mem h))]
  have hm : I.map j=((normalizedFactors I).bind M).prod := by
    exact (congrArg (Ideal.map j) (Ideal.prod_normalizedFactors_eq_self hI).symm).trans (hprod _ hP)
  rw [hm,normalizedFactors_prod_of_prime]
  intro P h
  obtain ⟨Q,hQ,hPQ⟩ := Multiset.mem_bind.mp h
  exact hM Q hQ P hPQ
theorem prime_ideal_mem_of_prod_le
    (Q : Ideal S) (hQ : Prime Q) (T : Multiset (Ideal S))
    (hT : ∀ P∈T,Prime P) (h : T.prod≤Q) : Q∈T := by
  have hD := Ideal.dvd_iff_le.mpr h
  induction T using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero] at hD
    exact (hQ.not_isUnit (isUnit_iff_dvd_one.mpr hD)).elim
  | cons P T ih =>
    rw [Multiset.prod_cons] at hD
    rcases hQ.dvd_mul.mp hD with hP | hRest
    · have hp : P.IsPrime := Ideal.isPrime_iff_bot_or_prime.mpr (Or.inr (hT P (by simp)))
      have hq : Q.IsPrime := Ideal.isPrime_iff_bot_or_prime.mpr (Or.inr hQ)
      have hMax : P.IsMaximal := hp.isMaximal (hT P (by simp)).ne_zero
      have he := hMax.eq_of_le hq.ne_top (Ideal.dvd_iff_le.mp hP)
      exact Multiset.mem_cons.mpr (Or.inl he.symm)
    · exact Multiset.mem_cons_of_mem
        (ih (fun U hU => hT U (Multiset.mem_cons_of_mem hU)) (Ideal.dvd_iff_le.mp hRest) hRest)
set_option synthInstance.maxHeartbeats 100000 in
theorem normalizedFactors_ideal_map_count_eq
    (j : R →+* S) (I : Ideal R) (hI : I≠⊥)
    (M : Ideal R → Multiset (Ideal S))
    (hP : ∀ P∈normalizedFactors I, P.map j=(M P).prod)
    (hM : ∀ P∈normalizedFactors I,∀ Q∈M P,Prime Q)
    (hD : ∀ P∈normalizedFactors I,(M P).Nodup)
    (Q : Ideal S) (hQ : Prime Q) :
    letI : DecidableEq (Ideal R) := Classical.decEq _
    letI : DecidableEq (Ideal S) := Classical.decEq _
    (normalizedFactors (I.map j)).count Q=(normalizedFactors I).count (Q.comap j) := by
  classical
  rw [normalizedFactors_ideal_map_expand j I hI M hP hM]
  let T := normalizedFactors I
  have hcount (P : Ideal R) (hp : P∈T) :
      (M P).count Q=if P=Q.comap j then 1 else 0 := by
    have hm : Q∈M P ↔ P=Q.comap j := by
      constructor
      · intro hmem
        have hqp := Ideal.dvd_iff_le.mp (Multiset.dvd_prod hmem)
        have hle : P≤Q.comap j := Ideal.map_le_iff_le_comap.mp (by rwa [hP P hp])
        have hpr : Prime P := prime_of_normalized_factor _ hp
        have hPM := (Ideal.isPrime_iff_bot_or_prime.mpr (Or.inr hpr)).isMaximal hpr.ne_zero
        have htop := (Ideal.isPrime_iff_bot_or_prime.mpr (Or.inr hQ)).ne_top
        exact hPM.eq_of_le (Ideal.comap_ne_top _ htop) hle
      · intro he
        have hle : P.map j≤Q := Ideal.map_le_iff_le_comap.mpr he.le
        rw [hP P hp] at hle
        exact prime_ideal_mem_of_prod_le Q hQ (M P) (hM P hp) hle
    by_cases he : P=Q.comap j
    · simpa only [if_pos he] using Multiset.count_eq_one_of_mem (hD P hp) (hm.mpr he)
    · simp only [if_neg he]
      exact Multiset.count_eq_zero.mpr (he ∘ hm.mp)
  change (T.bind M).count Q=T.count (Q.comap j)
  have aux (U : Multiset (Ideal R)) (hUT : U≤T) :
      (U.bind M).count Q=U.count (Q.comap j) := by
    induction U using Multiset.induction_on with
    | empty => simp
    | cons P U ih =>
      rw [Multiset.cons_bind,Multiset.count_add,hcount P (Multiset.mem_of_le hUT (by simp)),
        ih ((Multiset.le_cons_self _ _).trans hUT),Multiset.count_cons]
      by_cases hp : P=Q.comap j
      · simp [hp,Nat.add_comm]
      · simp [hp,Ne.symm hp]
  exact aux T le_rfl
end DotFaltReciprocity
end
