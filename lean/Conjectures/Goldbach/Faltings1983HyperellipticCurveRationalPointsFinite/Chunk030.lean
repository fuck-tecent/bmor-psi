import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk029

-- FaltReciprocalFullReciprocityWithContent
section
open Polynomial
namespace DotFaltReciprocity
open DotFaltIncidence
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000 in
theorem reciprocal_param_reciprocity_with_content
    (g k : ℕ) (hg : 0<g) (hk : g+1≤k) (c a b : K) (hc : c≠0) (ha : a≠0)
    (hQ : b^2=a+c*a^(2*g+2))
    (A B D : K[X]) (hBn : B≠0) (hcop : IsCoprime A B) (hDs : D.Splits)
    (hA : A.natDegree≤k) (hB : B.natDegree≤k-(g+1))
    (hNn : A^2-B^2*(X^(2*g+1)+C c)≠0)
    (hNs : (A^2-B^2*(X^(2*g+1)+C c)).Splits)
    (hcap : (A^2-B^2*(X^(2*g+1)+C c)).natDegree≤2*k) :
    let s := D.natDegree
    let N := A^2-B^2*(X^(2*g+1)+C c)
    let α : K[X] := C b-C a*X
    let q : (K[X])[X] := C α*X^(g+1)+C (X:K[X])*X^g
    let r : (K[X])[X] := X^(g+1)+C (X:K[X])
    let f : (K[X])[X] := X^(2*g+1)+C (C c)
    let Q := q^2-f
    let G := C (C (-c)⁻¹)*Q.reflect (2*g+2)
    let H := ((D*A).map C).reflect (s+k)+((D*B).map C).reflect (s+k-(g+1))*(C α+C (X:K[X])*X)
    let R := r^2-f
    let J := (D*A).map C+(D*B).map C*r
    ∃ V : K[X], (∀ z : K, N.eval z=0 → B.eval z≠0 ∧ V.eval z=A.eval z/B.eval z) ∧
      C ((-c)^(s+k))*(Algebra.norm (K[X]) (AdjoinRoot.mk G H))*
        (paramScalarProduct D R*paramPrincipalProduct N V r) =
      (Algebra.norm (K[X]) (AdjoinRoot.mk R J))*
        (α^(2*k-N.natDegree)*(paramScalarProduct D Q*paramPrincipalProduct N V q)) := by
  intro s N α q r f Q G H R J
  obtain ⟨V,hV,hP⟩ := reciprocal_principal_parameter_at_closed_point g k hg hk c a b hc ha
    hQ A B hA hB hBn hcop hNn hNs hcap
  refine ⟨V,hV,?_⟩
  obtain ⟨hQd,hQ0,hGM,hGn,hRM,hRD⟩ :=
    reciprocal_parameter_relation_properties g hg c a b hc
  have hGE : G=C (C (-c⁻¹))*Q.reflect (2*g+2) := by simp only [G,inv_neg]
  have hGd : G.natDegree=2*g+2 := by simpa only [G,inv_neg] using hGn
  have hGM' : G.Monic := by simpa only [G,inv_neg] using hGM
  have hsQ := reciprocal_content_param_norm (2*g+2) c hc Q G hQd hQ0 hGE hGM' hGd D hDs
  have hsR := affine_scalar_content_param_norm (g+1) R hRM hRD D hDs
  let Hp := (A.map C).reflect k+(B.map C).reflect (k-(g+1))*(C α+C (X:K[X])*X)
  let Jp := A.map C+B.map C*r
  have hHN : Algebra.norm (K[X]) (AdjoinRoot.mk G H) =
      (Algebra.norm (K[X]) (AdjoinRoot.mk G ((D.map C).reflect s)))*
      (Algebra.norm (K[X]) (AdjoinRoot.mk G Hp)) := by
    have he := reflect_pencil_section_content g k s hk D A B le_rfl hA hB (C α+C (X:K[X])*X)
    change H=(D.map C).reflect s*Hp at he
    rw [he,map_mul,map_mul]
  rw [hHN,norm_mk_affine_pencil_content]
  change C ((-c)^k)*Algebra.norm (K[X]) (AdjoinRoot.mk G Hp)*paramPrincipalProduct N V r =
    Algebra.norm (K[X]) (AdjoinRoot.mk R Jp)*(α^(2*k-N.natDegree)*paramPrincipalProduct N V q) at hP
  rw [map_pow] at hP hsQ ⊢
  rw [show 2*g+2=2*(g+1) by omega] at hsQ
  exact add_content_to_capped_reciprocity (C (-c)) _ _ _ _ _ _ _ _ _ α k s _ hP hsQ hsR
end DotFaltReciprocity
end

-- FaltCappedReciprocalPrimitiveLocalLog
section
open Polynomial
namespace DotFaltGraphHomogenize
open DotFaltReciprocity
variable {K : Type*} [Field K]
noncomputable def cappedPrimitiveZeros (N : K[X]) (k : ℕ) : Multiset (Option K) :=
  (N.roots.map some)+Multiset.replicate k none
theorem capped_reciprocal_primitive_section_log
    (μ : K[X] →* ℝ) (g : ℕ) (N V : K[X]) (a b : K) (k : ℕ)
    (δ : Option K → ℝ) (E : ℝ) (S Dt Dr : K[X]) (h R : ℝ)
    (hH : 0<h) (hR : 0<R) (hScale : 0<μ S) (hDr : 0<μ Dr)
    (hNorm : μ Dt=h*R)
    (hrec :
      let α : K[X] := C b-C a*X
      let q : (K[X])[X] := C α*X^(g+1)+C (X:K[X])*X^g
      let r : (K[X])[X] := X^(g+1)+C (X:K[X])
      S*Dt*paramPrincipalProduct N V r =
        Dr*(α^k*paramPrincipalProduct N V q))
    (ht : ∀ x∈cappedPrimitiveZeros N k,
      0<μ (x.elim (C b-C a*X) (fun z => -reciprocalTestFactor g a b z (-(V.eval z)))))
    (hr : ∀ x∈cappedPrimitiveZeros N k,
      0<μ (x.elim 1 (fun z => -referenceFactor g z (-(V.eval z)))))
    (hd : ∀ x∈cappedPrimitiveZeros N k,0<δ x)
    (hCompare : ∀ x∈cappedPrimitiveZeros N k,
      |Real.log (μ (x.elim (C b-C a*X) (fun z => -reciprocalTestFactor g a b z (-(V.eval z)))) /
        μ (x.elim 1 (fun z => -referenceFactor g z (-(V.eval z))))) - Real.log (δ x)| ≤ E) :
    |Real.log ((cappedPrimitiveZeros N k).map δ).prod-Real.log h-Real.log (μ S)| ≤
      ((cappedPrimitiveZeros N k).card:ℝ)*E+|Real.log R|+|Real.log (μ Dr)| := by
  let s := cappedPrimitiveZeros N k
  let α : K[X] := C b-C a*X
  let test : Option K → K[X] := fun x => x.elim α (fun z => -reciprocalTestFactor g a b z (-(V.eval z)))
  let ref : Option K → K[X] := fun x => x.elim 1 (fun z => -referenceFactor g z (-(V.eval z)))
  have hP : (s.map test).prod =
      α^k*paramPrincipalProduct N V (C α*X^(g+1)+C (X:K[X])*X^g) := by
    rw [reciprocal_test_principal_point_factors]
    simp only [s,cappedPrimitiveZeros,Multiset.map_add,Multiset.prod_add,
      Multiset.map_map,Multiset.map_replicate,Multiset.prod_replicate,test,Function.comp_apply,Option.elim]
    rw [mul_comm]
  have hQ : (s.map ref).prod = paramPrincipalProduct N V (X^(g+1)+C (X:K[X])) := by
    rw [reference_principal_point_factors]
    simp only [s,cappedPrimitiveZeros,Multiset.map_add,Multiset.prod_add,
      Multiset.map_map,Multiset.map_replicate,Multiset.prod_replicate,ref,Function.comp_apply,Option.elim,
      one_pow,mul_one]
  have he : S*Dt*(s.map ref).prod=Dr*(s.map test).prod := by
    rw [hP,hQ]
    exact hrec
  exact capped_section_log_of_multiplicative_reciprocity μ s test ref δ E ht hr hd hCompare S Dt Dr
    h R hH hR hScale hDr hNorm he
end DotFaltGraphHomogenize
end

-- FaltCappedFullSupportCard
section
open Polynomial
namespace DotFaltReciprocity
noncomputable def cappedFullSupport {K : Type*} [Field K]
    (D N : K[X]) (e : ℕ) : Multiset (Option (K ⊕ (K × Bool))) :=
  ((N.roots.map (fun z => some (Sum.inl z))) +
    ((D.roots.map (fun z => some (Sum.inr (z,false)))) +
      (D.roots.map (fun z => some (Sum.inr (z,true)))))) +
  Multiset.replicate e none
theorem capped_full_support_card
    {K : Type*} [Field K] (D N : K[X]) (k : ℕ)
    (hD : D.Splits) (hN : N.Splits) (hd : 2*D.natDegree+N.natDegree≤2*k) :
    (cappedFullSupport D N (2*k-(2*D.natDegree+N.natDegree))).card=2*k := by
  simp only [cappedFullSupport,Multiset.card_add,Multiset.card_map,Multiset.card_replicate,
    ←hD.natDegree_eq_card_roots,←hN.natDegree_eq_card_roots]
  omega
end DotFaltReciprocity
end

-- FaltParamScalarProductTwoSheets
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem param_scalar_product_two_sheets (D f : K[X]) (q : (K[X])[X]) (y : K → K)
    (hcurve : ∀ x∈D.roots,y x ^ 2=f.eval x) :
    paramScalarProduct D (q^2-f.map C) =
      (D.roots.map fun x => q.eval (C x)-C (y x)).prod*
        (D.roots.map fun x => q.eval (C x)+C (y x)).prod := by
  unfold paramScalarProduct
  rw [←Multiset.prod_map_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro x hx
  have hf : (f.map C).eval (C x)=C (f.eval x) := by
    rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
  rw [eval_sub,eval_pow,hf,←hcurve x hx,map_pow]
  ring
end DotFaltReciprocity
end

-- FaltFullPencilPointProduct
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
noncomputable def fullPencilPointFactor (V : K[X]) (y : K → K)
    (q : (K[X])[X]) (top : K[X]) : Option (K ⊕ (K × Bool)) → K[X]
  | none => top
  | some (Sum.inl z) => C (V.eval z)+q.eval (C z)
  | some (Sum.inr (z,false)) => q.eval (C z)-C (y z)
  | some (Sum.inr (z,true)) => q.eval (C z)+C (y z)
theorem full_pencil_point_product (D N V f : K[X]) (y : K → K)
    (q : (K[X])[X]) (top : K[X]) (e : ℕ)
    (hy : ∀ z∈D.roots, y z ^ 2 = f.eval z) :
    (((cappedFullSupport D N e).map (fullPencilPointFactor V y q top)).prod) =
      top^e*(paramScalarProduct D (q^2-f.map C)*paramPrincipalProduct N V q) := by
  rw [param_scalar_product_two_sheets D f q y hy]
  simp only [cappedFullSupport,Multiset.map_add,Multiset.map_map,Multiset.map_replicate,
    Multiset.prod_add,Multiset.prod_replicate,Function.comp_apply,fullPencilPointFactor,
    paramPrincipalProduct]
  rw [mul_comm _ (top^e)]
  congr 1
  exact mul_comm _ _
theorem full_pencil_section_log (μ : K[X] →* ℝ) (D N V f : K[X]) (y : K → K)
    (q r : (K[X])[X]) (top : K[X]) (e : ℕ)
    (hy : ∀ z∈D.roots, y z ^ 2 = f.eval z)
    (δ : Option (K ⊕ (K × Bool)) → ℝ) (E h R : ℝ) (S Dt Dr : K[X])
    (hh : 0<h) (hR : 0<R) (hS : 0<μ S) (hDr : 0<μ Dr) (hDt : μ Dt=h*R)
    (ht : ∀ z∈cappedFullSupport D N e,0<μ (fullPencilPointFactor V y q top z))
    (hr : ∀ z∈cappedFullSupport D N e,0<μ (fullPencilPointFactor V y r 1 z))
    (hd : ∀ z∈cappedFullSupport D N e,0<δ z)
    (hE : ∀ z∈cappedFullSupport D N e,
      |Real.log (μ (fullPencilPointFactor V y q top z)/
        μ (fullPencilPointFactor V y r 1 z))-Real.log (δ z)|≤E)
    (hrec : S*Dt*(paramScalarProduct D (r^2-f.map C)*paramPrincipalProduct N V r) =
      Dr*(top^e*(paramScalarProduct D (q^2-f.map C)*paramPrincipalProduct N V q))) :
    |Real.log ((cappedFullSupport D N e).map δ).prod-Real.log h-Real.log (μ S)| ≤
      ((cappedFullSupport D N e).card:ℝ)*E+|Real.log R|+|Real.log (μ Dr)| := by
  apply DotFaltGraphHomogenize.capped_section_log_of_multiplicative_reciprocity
    μ _ _ _ δ E ht hr hd hE S Dt Dr h R hh hR hS hDr hDt
  rw [full_pencil_point_product D N V f y r 1 e hy,
    full_pencil_point_product D N V f y q top e hy,one_pow,one_mul]
  exact hrec
end DotFaltReciprocity
end

-- FaltFullPencilPointFactorsGeometric
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
def fullPencilPoint (V : K[X]) (y : K → K) :
    Option (K ⊕ (K × Bool)) → Option (K × K)
  | none => none
  | some (Sum.inl z) => some (z,-(V.eval z))
  | some (Sum.inr (z,false)) => some (z,y z)
  | some (Sum.inr (z,true)) => some (z,-(y z))
theorem full_pencil_point_factor_eval (V : K[X]) (y : K → K)
    (q : (K[X])[X]) (top : K[X]) (t : Option (K ⊕ (K × Bool))) :
    fullPencilPointFactor V y q top t =
      (fullPencilPoint V y t).elim top (fun P => q.eval (C P.1)-C P.2) := by
  rcases t with _ | (z | ⟨z,b⟩)
  · rfl
  · simp [fullPencilPointFactor,fullPencilPoint,sub_neg_eq_add,add_comm]
  · cases b
    · rfl
    · simp [fullPencilPointFactor,fullPencilPoint,sub_neg_eq_add]
theorem full_pencil_point_factor_reference (V : K[X]) (y : K → K)
    (g : ℕ) (t : Option (K ⊕ (K × Bool))) :
    fullPencilPointFactor V y (X^(g+1)+C (X:K[X])) 1 t =
      (fullPencilPoint V y t).elim 1 (fun P => -referenceFactor g P.1 P.2) := by
  rw [full_pencil_point_factor_eval]
  cases fullPencilPoint V y t with
  | none => rfl
  | some P =>
    simp only [Option.elim,referenceFactor,eval_add,eval_pow,eval_X,eval_C,map_pow,map_neg,map_sub,map_one]
    ring
theorem full_pencil_point_factor_affine (V : K[X]) (y : K → K)
    (g : ℕ) (a b : K) (t : Option (K ⊕ (K × Bool))) :
    fullPencilPointFactor V y (C (C b)+(X-C (C a))*(X^g+C (X:K[X]))) 1 t =
      (fullPencilPoint V y t).elim 1 (fun P => -affineTestFactor g a b P.1 P.2) := by
  rw [full_pencil_point_factor_eval]
  cases fullPencilPoint V y t with
  | none => rfl
  | some P =>
    simp only [Option.elim,affineTestFactor,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,
      map_pow,map_neg,map_sub,map_mul,map_add]
    ring
theorem full_pencil_point_factor_reciprocal (V : K[X]) (y : K → K)
    (g : ℕ) (a b : K) (t : Option (K ⊕ (K × Bool))) :
    fullPencilPointFactor V y
        (C (C b-C a*X)*X^(g+1)+C (X:K[X])*X^g) (C b-C a*X) t =
      (fullPencilPoint V y t).elim (C b-C a*X) (fun P => -reciprocalTestFactor g a b P.1 P.2) := by
  rw [full_pencil_point_factor_eval]
  cases fullPencilPoint V y t with
  | none => rfl
  | some P =>
    simp only [Option.elim,reciprocalTestFactor,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,
      map_pow,map_neg,map_sub,map_mul,map_one,pow_succ]
    ring
end DotFaltReciprocity
end

-- FaltArchPointFactorMahler
section
open Polynomial
namespace DotFaltReciprocity
theorem mahler_eq_gauss_linear (a b : ℂ) :
    (C a*X+C b).mahlerMeasure=(C a*X+C b).gaussNorm (normRingSeminorm ℂ) 1 := by
  rw [mahlerMeasure_C_mul_X_add_C,gauss_linear_eq_max_norm]
theorem mahler_neg_unchanged (P : ℂ[X]) : (-P).mahlerMeasure=P.mahlerMeasure := by
  rw [show -P=C (-1)*P by simp,mahlerMeasure_mul,mahlerMeasure_const,norm_neg,norm_one,one_mul]
theorem mahler_reference_product_by_gauss (g : ℕ) (N V : ℂ[X]) :
    (paramPrincipalProduct N V (X^(g+1)+C (X:ℂ[X]))).mahlerMeasure =
      (N.roots.map fun x => (referenceFactor g x (-(V.eval x))).gaussNorm
        (normRingSeminorm ℂ) 1).prod := by
  rw [reference_principal_point_factors]
  change archMahlerMeasure _=_
  rw [map_multiset_prod,Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  change (-(referenceFactor g x (-(V.eval x)))).mahlerMeasure=_
  rw [mahler_neg_unchanged]
  exact mahler_eq_gauss_linear _ _
end DotFaltReciprocity
end

-- FaltDistanceToInfinityExact
section
open Polynomial
namespace DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
noncomputable def graphDistanceToInfinity (g : ℕ) (x y : K) : ℝ :=
  max ((max 1 ‖x‖)^g) ‖y‖ / (max 1 ‖x‖)^(g+1)
theorem graphDistanceToInfinity_reciprocal (g : ℕ) (x y : K) (hx : 1<‖x‖) :
    graphDistanceToInfinity g x y=max ‖x⁻¹‖ ‖(x⁻¹)^(g+1)*y‖ := by
  have hx0 : 0<‖x‖ := zero_lt_one.trans hx
  unfold graphDistanceToInfinity
  rw [max_eq_right hx.le,norm_inv,norm_mul,norm_pow,norm_inv,inv_pow,div_eq_mul_inv]
  rw [max_mul_of_nonneg _ _ (inv_nonneg.mpr (pow_nonneg hx0.le _))]
  have he : ‖x‖^g*(‖x‖^(g+1))⁻¹=‖x‖⁻¹ := by
    rw [pow_succ]
    field_simp [hx0.ne']
  rw [he,mul_comm ‖y‖]
theorem reciprocal_top_factor_gauss_eq_distance_to_infinity
    (g : ℕ) (x y : K) (hx : 1<‖x‖) :
    (C ((x⁻¹)^(g+1)*y)-C x⁻¹*X).gaussNorm (normRingSeminorm K) 1=
      graphDistanceToInfinity g x y := by
  rw [graphDistanceToInfinity_reciprocal g x y hx,
    show (C ((x⁻¹)^(g+1)*y)-C x⁻¹*X : K[X])=
      C (-x⁻¹)*X+C ((x⁻¹)^(g+1)*y) by rw [map_neg]; ring,
    DotFaltReciprocity.gauss_linear_eq_max_norm,norm_neg]
end DotFaltActualTensorJet
end

-- FaltArchInfinityTopFactorLogError
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
noncomputable def actualArchInfinityFactor (g : ℕ) (T : ℝ) (a b : K) : K[X] :=
  if ‖a‖≤T then 1 else C ((a⁻¹)^(g+1)*b)-C a⁻¹*X
theorem arch_infinity_top_factor_log_error_uniform (g : ℕ) (c : K) (T : ℝ) (hT : 1≤T) :
    ∃ E : ℝ, 0≤E ∧ ∀ a b : K, b^2=a^(2*g+1)+c →
      |Real.log ((actualArchInfinityFactor g T a b).gaussNorm (normRingSeminorm K) 1)-
        Real.log (graphDistanceToInfinity g a b)|≤E := by
  let l := 1/T^(g+1)
  let u := max (T^g) (1+T^(2*g+1)+‖c‖)
  let E := max |Real.log l| |Real.log u|
  have hl : 0<l := by dsimp [l]; positivity
  have hE : 0≤E := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨E,hE,?_⟩
  intro a b hab
  by_cases ha : ‖a‖≤T
  · rw [actualArchInfinityFactor,if_pos ha,←C_1,gaussNorm_C]
    change |Real.log ‖(1:K)‖-Real.log (graphDistanceToInfinity g a b)|≤E
    rw [norm_one,Real.log_one,zero_sub,abs_neg]
    let A := max 1 ‖a‖
    have hA : 1≤A := le_max_left _ _
    have hAT : A≤T := max_le hT ha
    have hAp : 0<A^(g+1) := pow_pos (zero_lt_one.trans_le hA) _
    have hAp1 : 1≤A^(g+1) := one_le_pow₀ hA
    have hAg : 1≤max (A^g) ‖b‖ := (one_le_pow₀ hA).trans (le_max_left _ _)
    have hd₁ : l≤graphDistanceToInfinity g a b := by
      change 1/T^(g+1)≤max (A^g) ‖b‖/A^(g+1)
      exact (div_le_div_of_nonneg_left (by norm_num) hAp
        (pow_le_pow_left₀ (zero_le_one.trans hA) hAT _)).trans
        (div_le_div_of_nonneg_right hAg hAp.le)
    have hd₂ : graphDistanceToInfinity g a b≤u := by
      change max (A^g) ‖b‖/A^(g+1)≤_
      refine (div_le_self ((norm_nonneg _).trans (le_max_right _ _)) hAp1).trans ?_
      exact max_le ((pow_le_pow_left₀ (zero_le_one.trans hA) hAT _).trans (le_max_left _ _))
        ((arch_affine_ordinate_bounded g c a b T hT ha hab).trans (le_max_right _ _))
    exact log_abs_le_of_pos_bounds l u _ hl hd₁ hd₂
  · rw [actualArchInfinityFactor,if_neg ha,
      reciprocal_top_factor_gauss_eq_distance_to_infinity g a b (hT.trans_lt (lt_of_not_ge ha)),
      sub_self,abs_zero]
    exact hE
end DotFaltIncidence
end

-- FaltFullArchTaggedPointError
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
noncomputable def fullArchPencil (g : ℕ) (T : ℝ) (a b : ℂ) : (ℂ[X])[X] :=
  if ‖a‖≤T then C (C b)+(X-C (C a))*(X^g+C (X:ℂ[X]))
  else C (C ((a⁻¹)^(g+1)*b)-C a⁻¹*X)*X^(g+1)+C (X:ℂ[X])*X^g
theorem full_arch_tag_log_error (g : ℕ) (c : ℂ) (hc : c≠0) :
    ∃ T E : ℝ, 1≤T ∧ 0≤E ∧
      ∀ (a b : ℂ) (V : ℂ[X]) (y : ℂ → ℂ) (t : Option (ℂ ⊕ (ℂ × Bool))),
      b^2=a^(2*g+1)+c →
      (∀ P, fullPencilPoint V y t=some P → P.2^2=P.1^(2*g+1)+c) →
      let δ := (fullPencilPoint V y t).elim (graphDistanceToInfinity g a b)
        (fun P => localProjectiveGraphDistance g a b P.1 P.2)
      0<δ →
      let F := fullPencilPointFactor V y (fullArchPencil g T a b) (actualArchInfinityFactor g T a b) t
      let G := fullPencilPointFactor V y (X^(g+1)+C (X:ℂ[X])) 1 t
      |Real.log (F.mahlerMeasure/G.mahlerMeasure)-Real.log δ|≤E := by
  obtain ⟨T,E,hT,hE,hpoint⟩ := arch_actual_factor_log_error_uniform g c hc
  obtain ⟨E',hE',hinf⟩ := arch_infinity_top_factor_log_error_uniform g c T hT
  refine ⟨T,max E E',hT,hE.trans (le_max_left _ _),?_⟩
  intro a b V y t hab hcurve δ hδ F G
  have hf : F=(fullPencilPoint V y t).elim (actualArchInfinityFactor g T a b)
      (fun P => -actualArchTestFactor g T a b P.1 P.2) := by
    by_cases ha : ‖a‖≤T
    · simp only [F,fullArchPencil,actualArchInfinityFactor,actualArchTestFactor,if_pos ha]
      exact full_pencil_point_factor_affine V y g a b t
    · simp only [F,fullArchPencil,actualArchInfinityFactor,actualArchTestFactor,if_neg ha]
      exact full_pencil_point_factor_reciprocal V y g a⁻¹ ((a⁻¹)^(g+1)*b) t
  have hg := full_pencil_point_factor_reference V y g t
  change G=_ at hg
  rw [hf,hg]
  cases hp : fullPencilPoint V y t with
  | none =>
    simp only [δ,hp,Option.elim]
    change |Real.log ((actualArchInfinityFactor g T a b).mahlerMeasure/(1:ℂ[X]).mahlerMeasure)-
      Real.log (graphDistanceToInfinity g a b)|≤_
    rw [mahlerMeasure_one,div_one]
    have heq : (actualArchInfinityFactor g T a b).mahlerMeasure =
        (actualArchInfinityFactor g T a b).gaussNorm (normRingSeminorm ℂ) 1 := by
      by_cases ha : ‖a‖≤T
      · rw [actualArchInfinityFactor,if_pos ha,mahlerMeasure_one,←C_1,gaussNorm_C]
        exact (norm_one : ‖(1:ℂ)‖=1).symm
      · rw [actualArchInfinityFactor,if_neg ha,
          show C ((a⁻¹)^(g+1)*b)-C a⁻¹*X = C (-(a⁻¹))*X+C ((a⁻¹)^(g+1)*b) by rw [map_neg]; ring,
          mahler_eq_gauss_linear]
    rw [heq]
    exact (hinf a b hab).trans (le_max_right _ _)
  | some P =>
    have hd : 0<localProjectiveGraphDistance g a b P.1 P.2 := by simpa only [δ,hp,Option.elim] using hδ
    simp only [δ,hp,Option.elim]
    change |Real.log ((-(actualArchTestFactor g T a b P.1 P.2)).mahlerMeasure/
      (-(referenceFactor g P.1 P.2)).mahlerMeasure)-
        Real.log (localProjectiveGraphDistance g a b P.1 P.2)|≤_
    rw [mahler_neg_unchanged,mahler_neg_unchanged]
    have ht : (actualArchTestFactor g T a b P.1 P.2).mahlerMeasure=
        (actualArchTestFactor g T a b P.1 P.2).gaussNorm (normRingSeminorm ℂ) 1 := by
      by_cases ha : ‖a‖≤T
      · rw [actualArchTestFactor,if_pos ha,affineTestFactor,mahler_eq_gauss_linear]
      · rw [actualArchTestFactor,if_neg ha,reciprocalTestFactor,mahler_eq_gauss_linear]
    rw [ht,show (referenceFactor g P.1 P.2).mahlerMeasure=
      (referenceFactor g P.1 P.2).gaussNorm (normRingSeminorm ℂ) 1 by
        rw [referenceFactor,mahler_eq_gauss_linear]]
    exact (hpoint a b P.1 P.2 hab (hcurve P hp) hd).trans (le_max_left _ _)
end DotFaltIncidence
end

-- FaltFullFiniteTaggedPointError
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
noncomputable def fullFinitePencil (g : ℕ) (a b : K) : (K[X])[X] :=
  if ‖a‖≤1 then C (C b)+(X-C (C a))*(X^g+C (X:K[X]))
  else C (C ((a⁻¹)^(g+1)*b)-C a⁻¹*X)*X^(g+1)+C (X:K[X])*X^g
theorem full_finite_tag_log_error
    (hna : IsNonarchimedean (norm : K → ℝ))
    (g : ℕ) (c a b : K) (hc : ‖c‖≤1) (hc₀ : c≠0)
    (V : K[X]) (y : K → K) (t : Option (K ⊕ (K × Bool)))
    (hab : b^2=a^(2*g+1)+c)
    (hcurve : ∀ P, fullPencilPoint V y t=some P → P.2^2=P.1^(2*g+1)+c) :
    let δ := (fullPencilPoint V y t).elim (graphDistanceToInfinity g a b)
      (fun P => localProjectiveGraphDistance g a b P.1 P.2)
    let F := fullPencilPointFactor V y (fullFinitePencil g a b) (actualArchInfinityFactor g 1 a b) t
    let G := fullPencilPointFactor V y (X^(g+1)+C (X:K[X])) 1 t
    |Real.log (unitGaussMeasure hna F/unitGaussMeasure hna G)-Real.log δ|≤|Real.log ‖c‖| := by
  intro δ F G
  have hf : F=(fullPencilPoint V y t).elim (actualArchInfinityFactor g 1 a b)
      (fun P => -actualLocalTestFactor g a b P.1 P.2) := by
    by_cases ha : ‖a‖≤1
    · simp only [F,fullFinitePencil,actualArchInfinityFactor,actualLocalTestFactor,if_pos ha]
      exact full_pencil_point_factor_affine V y g a b t
    · simp only [F,fullFinitePencil,actualArchInfinityFactor,actualLocalTestFactor,if_neg ha]
      exact full_pencil_point_factor_reciprocal V y g a⁻¹ ((a⁻¹)^(g+1)*b) t
  have hg := full_pencil_point_factor_reference V y g t
  change G=_ at hg
  rw [hf,hg]
  cases hp : fullPencilPoint V y t with
  | none =>
    simp only [δ,hp,Option.elim,map_one,div_one]
    have heq : unitGaussMeasure hna (actualArchInfinityFactor g 1 a b) =
        graphDistanceToInfinity g a b := by
      by_cases ha : ‖a‖≤1
      · rw [actualArchInfinityFactor,if_pos ha,map_one]
        have hb := affine_ordinate_is_in_unit_disk hna g c a b hc ha hab
        simp [graphDistanceToInfinity,max_eq_left ha,max_eq_left hb]
      · rw [actualArchInfinityFactor,if_neg ha]
        exact reciprocal_top_factor_gauss_eq_distance_to_infinity g a b (lt_of_not_ge ha)
    rw [heq,sub_self,abs_zero]
    exact abs_nonneg _
  | some P =>
    simp only [δ,hp,Option.elim]
    change |Real.log ((-(actualLocalTestFactor g a b P.1 P.2)).gaussNorm (normRingSeminorm K) 1/
      (-(referenceFactor g P.1 P.2)).gaussNorm (normRingSeminorm K) 1)-
        Real.log (localProjectiveGraphDistance g a b P.1 P.2)|≤_
    rw [gauss_neg_unchanged,gauss_neg_unchanged]
    exact actual_nonarch_point_factor_log_error hna g c a b P.1 P.2 hc hc₀ hab (hcurve P hp)
end DotFaltIncidence
end

-- FaltFullTaggedSupportValidity
section
open Polynomial
namespace DotFaltReciprocity
open DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem graph_distance_positive_of_ne (g : ℕ) (a b x y : K)
    (h : (a,b)≠(x,y)) : 0<localProjectiveGraphDistance g a b x y := by
  let m : WedgeCoords g × WedgeCoords g → ℝ := fun ij =>
    ‖powOrdinate g a b ij.1*powOrdinate g x y ij.2-
      powOrdinate g a b ij.2*powOrdinate g x y ij.1‖
  let i : WedgeCoords g := Sum.inl 0
  have hs : 0<Finset.univ.sup' Finset.univ_nonempty m := by
    by_cases hx : a=x
    · have hy : y-b≠0 := sub_ne_zero.mpr (fun he => h (Prod.ext hx he.symm))
      have hm : m (i,Sum.inr ())=‖y-b‖ := by simp [m,i,powOrdinate]
      exact (norm_pos_iff.mpr hy).trans_le
        (hm ▸ Finset.le_sup' (f:=m) (Finset.mem_univ (i,Sum.inr ())))
    · let j : WedgeCoords g := Sum.inl ⟨1,by omega⟩
      have hm : m (i,j)=‖x-a‖ := by simp [m,i,j,powOrdinate]
      exact (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hx))).trans_le
        (hm ▸ Finset.le_sup' (f:=m) (Finset.mem_univ (i,j)))
  change 0<Finset.univ.sup' Finset.univ_nonempty m / _
  exact div_pos hs (by positivity)
theorem full_pencil_tag_curve (g : ℕ) (c : K) (D N V : K[X]) (y : K → K)
    (hN : N≠0) (hNV : N∣(X^(2*g+1)+C c)-V^2)
    (hy : ∀ z∈D.roots,y z^2=(X^(2*g+1)+C c).eval z)
    (e : ℕ) (t : Option (K ⊕ (K × Bool))) (ht : t∈cappedFullSupport D N e) :
    ∀ P, fullPencilPoint V y t=some P → P.2^2=P.1^(2*g+1)+c := by
  intro P hP
  rcases t with _ | (z | ⟨z,b⟩)
  · simp [fullPencilPoint] at hP
  · have hz : z∈N.roots := by simpa [cappedFullSupport,Multiset.mem_replicate] using ht
    have hp : (z,-(V.eval z))=P := Option.some.inj hP
    subst P
    simpa only [eval_add,eval_pow,eval_X,eval_C] using
      norm_root_point_lies_on_curve N V (X^(2*g+1)+C c) hN hNV z hz
  · cases b
    · have hz : z∈D.roots := by simpa [cappedFullSupport,Multiset.mem_replicate] using ht
      have hp : (z,y z)=P := Option.some.inj hP
      subst P
      simpa only [eval_add,eval_pow,eval_X,eval_C] using hy z hz
    · have hz : z∈D.roots := by simpa [cappedFullSupport,Multiset.mem_replicate] using ht
      have hp : (z,-(y z))=P := Option.some.inj hP
      subst P
      simpa only [neg_sq,eval_add,eval_pow,eval_X,eval_C] using hy z hz
theorem full_pencil_tag_distance_positive
    (g : ℕ) (a b : K) (V : K[X]) (y : K → K) (t : Option (K ⊕ (K × Bool)))
    (ht : fullPencilPoint V y t≠some (a,b)) :
    0<(fullPencilPoint V y t).elim (graphDistanceToInfinity g a b)
      (fun P => localProjectiveGraphDistance g a b P.1 P.2) := by
  cases hp : fullPencilPoint V y t with
  | none =>
    change 0<graphDistanceToInfinity g a b
    dsimp [graphDistanceToInfinity]
    positivity
  | some P =>
    change 0<localProjectiveGraphDistance g a b P.1 P.2
    exact graph_distance_positive_of_ne g _ _ _ _ (fun h => ht (hp.trans (congrArg some h.symm)))
end DotFaltReciprocity
end

-- FaltPencilTestPositiveFromReciprocity
section
namespace DotFaltGraphHomogenize
theorem pencil_test_positive_from_reciprocity
    {I P : Type*} [CommMonoid P] (μ : P →* ℝ) (hμ : ∀ x,0≤μ x)
    (s : Multiset I) (test ref : I → P)
    (S Dt Dr : P) (hS : 0<μ S) (hDt : 0<μ Dt)
    (href : ∀ i∈s,0<μ (ref i))
    (hrec : S*Dt*(s.map ref).prod=Dr*(s.map test).prod) :
    ∀ i∈s,0<μ (test i) := by
  have hr : 0<μ (s.map ref).prod := by
    rw [map_multiset_prod,Multiset.map_map]
    apply Multiset.prod_pos
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hx
    exact href i hi
  have hprod : μ Dr * ((s.map (μ ∘ test)).prod) ≠ 0 := by
    rw [←Multiset.map_map,←map_multiset_prod,←map_mul,←hrec,map_mul,map_mul]
    exact (mul_pos (mul_pos hS hDt) hr).ne'
  intro i hi
  refine lt_of_le_of_ne (hμ _) (Ne.symm ?_)
  intro he
  have hz : (0:ℝ)∈s.map (μ ∘ test) := Multiset.mem_map.mpr ⟨i,hi,he⟩
  exact hprod (by rw [Multiset.prod_eq_zero_iff.mpr hz,mul_zero])
end DotFaltGraphHomogenize
end

-- FaltArchFullSectionComparison
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet DotFaltGraphHomogenize
theorem arch_full_section_comparison (g : ℕ) (c : ℂ) (hc : c≠0) :
    ∃ T E : ℝ, 1≤T ∧ 0≤E ∧ ∀ (a b : ℂ) (D N V : ℂ[X]) (y : ℂ → ℂ)
      (k e : ℕ) (S Dt Dr : ℂ[X]) (h R : ℝ),
      b^2=a^(2*g+1)+c → N≠0 → N∣(X^(2*g+1)+C c)-V^2 →
      (∀ z∈D.roots,y z^2=(X^(2*g+1)+C c).eval z) →
      (cappedFullSupport D N e).card=2*k →
      (∀ t∈cappedFullSupport D N e,fullPencilPoint V y t≠some (a,b)) →
      0<h → 0<R → 0<S.mahlerMeasure → 0<Dr.mahlerMeasure → Dt.mahlerMeasure=h*R →
      let f : ℂ[X] := X^(2*g+1)+C c
      let q := fullArchPencil g T a b
      let top := actualArchInfinityFactor g T a b
      let r : (ℂ[X])[X] := X^(g+1)+C (X:ℂ[X])
      S*Dt*(paramScalarProduct D (r^2-f.map C)*paramPrincipalProduct N V r) =
        Dr*(top^e*(paramScalarProduct D (q^2-f.map C)*paramPrincipalProduct N V q)) →
      let δ := fun t => (fullPencilPoint V y t).elim (graphDistanceToInfinity g a b)
        (fun P => localProjectiveGraphDistance g a b P.1 P.2)
      |Real.log ((cappedFullSupport D N e).map δ).prod-Real.log h-Real.log S.mahlerMeasure| ≤
        (2*(k:ℝ))*E+|Real.log R|+|Real.log Dr.mahlerMeasure| := by
  obtain ⟨T,E,hT,hE,hpoint⟩ := full_arch_tag_log_error g c hc
  refine ⟨T,E,hT,hE,?_⟩
  intro a b D N V y k e S Dt Dr h R hab hN hNV hy hcard hsep hh hR hS hDr hDt f q top r hrec δ
  let A := cappedFullSupport D N e
  let test := fullPencilPointFactor V y q top
  let ref := fullPencilPointFactor V y r 1
  have hr (i : _) (_hi : i∈A) : 0<archMahlerMeasure (ref i) := by
    change 0<(ref i).mahlerMeasure
    rw [show ref i=(fullPencilPoint V y i).elim 1 (fun P => -referenceFactor g P.1 P.2) from
      full_pencil_point_factor_reference V y g i]
    cases fullPencilPoint V y i with
    | none => simp only [Option.elim,mahlerMeasure_one,zero_lt_one]
    | some P =>
      simp only [Option.elim,mahler_neg_unchanged,referenceFactor,mahler_eq_gauss_linear,
        gauss_linear_eq_max_norm,norm_neg,norm_one]
      exact zero_lt_one.trans_le (le_max_left _ _)
  have heq : S*Dt*(A.map ref).prod=Dr*(A.map test).prod := by
    dsimp only [A,test,ref]
    rw [full_pencil_point_product D N V f y r 1 e hy,
      full_pencil_point_product D N V f y q top e hy,one_pow,one_mul]
    exact hrec
  have ht := pencil_test_positive_from_reciprocity archMahlerMeasure
    (fun p => p.mahlerMeasure_nonneg) A test ref S Dt Dr hS
    (show 0<Dt.mahlerMeasure by rw [hDt]; exact mul_pos hh hR) hr heq
  have hd (i : _) (hi : i∈A) : 0<δ i :=
    full_pencil_tag_distance_positive g a b V y i (hsep i hi)
  have hp (i : _) (hi : i∈A) :
      |Real.log (archMahlerMeasure (test i)/archMahlerMeasure (ref i))-Real.log (δ i)|≤E :=
    hpoint a b V y i hab (full_pencil_tag_curve g c D N V y hN hNV hy e i hi) (hd i hi)
  have H := capped_section_log_of_multiplicative_reciprocity archMahlerMeasure A
    test ref δ E ht hr hd hp S Dt Dr h R hh hR hS hDr hDt heq
  have Hcard : (A.card:ℝ)=2*(k:ℝ) := by exact_mod_cast hcard
  rw [Hcard] at H
  exact H
end DotFaltIncidence
end

-- FaltSharedArchSectionCutoff
section
namespace DotFaltIncidence
noncomputable def sharedArchSectionCutoff (g : ℕ) (c : ℚ) (hc : c≠0) : ℝ :=
  Classical.choose (arch_full_section_comparison g (c:ℂ) (by exact_mod_cast hc))
end DotFaltIncidence
end

-- FaltResidualCertificateBound
section
open scoped BigOperators
namespace DotFaltReciprocity
theorem residual_norm_lower_of_certificate
    {R ι : Type*} [CommRing R] (ν : RingSeminorm R)
    (S : Finset ι) (hS : S.Nonempty) (a b : ι → R) (C : ℝ)
    (hC : 0<C) (hAsum : ∑ i ∈ S, ν (a i)≤C)
    (hunit : ν (∑ i ∈ S, a i*b i)=1) :
    ∃ i ∈ S, C⁻¹≤ν (b i) := by
  classical
  let B := S.sup' hS (fun i => ν (b i))
  obtain ⟨i,hi,hBi⟩ := Finset.exists_mem_eq_sup' hS (fun i => ν (b i))
  have hbB (j : ι) (hj : j ∈ S) : ν (b j)≤B := Finset.le_sup' (fun i => ν (b i)) hj
  have hB : 0≤B := by rw [show B=ν (b i) from hBi]; exact apply_nonneg _ _
  have hsum (U : Finset ι) : ν (∑ i ∈ U,a i*b i)≤∑ i ∈ U,ν (a i*b i) := by
    induction U using Finset.induction_on with
    | empty => simp
    | insert i U hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact (map_add_le_add ν _ _).trans (add_le_add le_rfl ih)
  have h1 : 1≤C*B := calc
    1 = ν (∑ i ∈ S,a i*b i) := hunit.symm
    _ ≤ ∑ i ∈ S,ν (a i*b i) := hsum S
    _ ≤ ∑ i ∈ S,ν (a i)*B := Finset.sum_le_sum
      (fun j hj => (map_mul_le_mul ν _ _).trans (mul_le_mul_of_nonneg_left (hbB j hj) (apply_nonneg _ _)))
    _ ≤ C*B := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hAsum hB
  refine ⟨i,hi,?_⟩
  rw [←hBi,←one_div]
  exact (div_le_iff₀ hC).2 (by rwa [mul_comm])
end DotFaltReciprocity
end

-- FaltGroundFieldCertificate
section
open MvPolynomial
open scoped BigOperators
namespace DotFaltReciprocity
theorem ground_field_certificate_of_zero_locus
    {k L σ ι : Type*} [Field k] [Field L] [Algebra k L] [IsAlgClosed L] [Finite σ] [Fintype ι]
    (F : ι → MvPolynomial σ k) (P : MvPolynomial σ k)
    (h : ∀ x : σ → L, (∀ i, aeval x (F i)=0) → aeval x P=0) :
    ∃ n : ℕ, ∃ w : ι → MvPolynomial σ k, P^n=∑ i, w i*F i := by
  let I := Ideal.span (Set.range F)
  have hV : P ∈ vanishingIdeal k (zeroLocus L I) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    apply h x
    intro i
    exact (mem_zeroLocus_iff.mp hx) (F i) (Ideal.subset_span ⟨i,rfl⟩)
  rw [vanishingIdeal_zeroLocus_eq_radical] at hV
  obtain ⟨n,hn⟩ := hV
  obtain ⟨w,hw⟩ := Ideal.mem_span_range_iff_exists_fun.mp hn
  exact ⟨n,w,hw.symm⟩
end DotFaltReciprocity
end

-- FaltReciprocalResidualFamily
section
open Polynomial
open scoped BigOperators
namespace DotFaltIncidence
open DotFaltReciprocity
abbrev RecipFamilyVars (A B : ℕ) := Bool ⊕ (Fin (A+1) ⊕ Fin (B+1))
noncomputable def recipFamilyCurve (g A B : ℕ) (c : ℚ) :
    MvPolynomial (RecipFamilyVars A B) ℚ :=
  MvPolynomial.X (Sum.inl true)^2-
    (MvPolynomial.X (Sum.inl false)+MvPolynomial.C c*MvPolynomial.X (Sum.inl false)^(2*g+2))
theorem reciprocal_residual_coefficient_family (g A B : ℕ) (hg : 0<g) (c : ℚ) (hc : c≠0) :
    ∃ d : ℕ, ∃ W : Fin (d+1) → MvPolynomial (RecipFamilyVars A B) ℚ,
      ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
        (x : RecipFamilyVars A B → K),
        MvPolynomial.aeval x (recipFamilyCurve g A B c)=0 →
        (∀ i, MvPolynomial.aeval x (W i)=0) →
        ∀ j : Fin (A+1) ⊕ Fin (B+1), x (Sum.inr j)=0 := by
  classical
  let σ := RecipFamilyVars A B
  let P := MvPolynomial σ ℚ
  let D := recipFamilyCurve g A B c
  let I : Ideal P := Ideal.span ({D}:Set P)
  let R := P ⧸ I
  let π : P →+* R := Ideal.Quotient.mk I
  have hD₀ : MvPolynomial.aeval (fun _ : σ => (0:ℚ)) D=0 := by
    simp [D,recipFamilyCurve,zero_pow (show 2*g+2≠0 by omega)]
  let e₀ : R →+* ℚ := Ideal.Quotient.lift I
    ((MvPolynomial.aeval (fun _ : σ => (0:ℚ))).toRingHom)
    (Ideal.span_le.mpr (by
      intro p hp
      have hp' : p=D := Set.mem_singleton_iff.mp hp
      subst p
      exact RingHom.mem_ker.mpr hD₀))
  letI : Nontrivial R := e₀.domain_nontrivial
  let u := π (MvPolynomial.X (Sum.inl false))
  let v := π (MvPolynomial.X (Sum.inl true))
  let a : R[X] := ∑ i : Fin (A+1), monomial i.val (π (MvPolynomial.X (Sum.inr (Sum.inl i))))
  let b : R[X] := ∑ i : Fin (B+1), monomial i.val (π (MvPolynomial.X (Sum.inr (Sum.inr i))))
  let cr := π (MvPolynomial.C c)
  let ci := π (MvPolynomial.C c⁻¹)
  have hi : ci*cr=1 := by
    change π (MvPolynomial.C c⁻¹)*π (MvPolynomial.C c)=1
    rw [←map_mul,←map_mul,inv_mul_cancel₀ hc,map_one,map_one]
  have hcurve : v^2=(X+C cr*X^(2*g+2) : R[X]).eval u := by
    have hD : π D=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    dsimp only [D,recipFamilyCurve] at hD
    simp only [map_sub,map_pow,map_mul,map_add] at hD
    simpa only [eval_add,eval_mul,eval_X,eval_C,eval_pow,u,v,cr] using sub_eq_zero.mp hD
  let q : (R[X])[X] := C (C v)+C (X:R[X])*(X-C (C u))
  obtain ⟨r,hr,hrm⟩ := reciprocal_pencil_residual_ring (2*g+2) (by omega)
    (C u) (C v) (X:R[X]) (C cr) (C ci)
    (by rw [←map_mul,hi,map_one])
    (by simpa only [eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow] using congrArg (C : R →+* R[X]) hcurve)
  let det: R[X] := Algebra.norm (R[X]) (AdjoinRoot.mk r (a.map C+b.map C*q))
  let d := det.natDegree
  choose W hW using (fun i : Fin (d+1) =>
    Ideal.Quotient.mk_surjective (I := I) (det.coeff i.val))
  refine ⟨d,W,?_⟩
  intro K _ _ _ x hx hzero j
  let φ := (MvPolynomial.aeval x : P →ₐ[ℚ] K)
  let e : R →+* K := Ideal.Quotient.lift I φ.toRingHom
    (Ideal.span_le.mpr (by
      intro f hf
      have hfe : f=D := Set.mem_singleton_iff.mp hf
      subst f
      exact RingHom.mem_ker.mpr hx))
  have he (F : P) : e (π F)=φ F := rfl
  have heu : e u=x (Sum.inl false) := by rw [he,MvPolynomial.aeval_X]
  have hev : e v=x (Sum.inl true) := by rw [he,MvPolynomial.aeval_X]
  have hec : e cr=(c:K) := by rw [he,MvPolynomial.aeval_C]; rfl
  have hsm : let f : K[X] := X+C (e cr)*X^(2*g+2)
      (2:K)*e v≠0 ∨ f.derivative.eval (e u)≠0 := by
    have h := congrArg e hcurve
    have heq : (e v)^2=(X+C (e cr)*X^(2*g+2) : K[X]).eval (e u) := by
      simpa only [eval_add,eval_mul,eval_X,eval_C,eval_pow,map_add,map_mul,map_pow] using h
    exact reciprocal_pencil_smooth_residue g (e cr) (e u) (e v) two_ne_zero (by exact_mod_cast (show 2*g+1≠0 by omega)) heq
  by_contra hj
  have hsec : a.map e≠0 ∨ b.map e≠0 := by
    rcases j with i | i
    · left
      intro hz
      have h := congrArg (fun P : K[X] => P.coeff i.val) hz
      rw [coeff_map,coeff_zero] at h
      have hh : a.coeff i.val=π (MvPolynomial.X (Sum.inr (Sum.inl i))) := by
        dsimp only [a]
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          have hne : i.val≠j.val := fun he => hj (Fin.ext he.symm)
          simp [coeff_monomial,hne,Ne.symm hne]
        · simp
      exact hj (by rwa [hh,he,MvPolynomial.aeval_X] at h)
    · right
      intro hz
      have h := congrArg (fun P : K[X] => P.coeff i.val) hz
      rw [coeff_map,coeff_zero] at h
      have hh : b.coeff i.val=π (MvPolynomial.X (Sum.inr (Sum.inr i))) := by
        dsimp only [b]
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          have hne : i.val≠j.val := fun he => hj (Fin.ext he.symm)
          simp [coeff_monomial,hne,Ne.symm hne]
        · simp
      exact hj (by rwa [hh,he,MvPolynomial.aeval_X] at h)
  have hn := reciprocal_universal_residue_determinant e (RingHom.id K)
    (2*g+2) (by omega) u v cr ci hi a b hcurve hsm (by simpa only [RingHom.id_comp] using hsec)
  obtain ⟨r',hr',_,hprim⟩ := hn
  have hrEq : r'=r := (monic_X_sub_C (C u)).isRegular.left (hr'.symm.trans hr)
  have hprim' : det.map e≠0 := by subst r'; exact hprim
  apply hprim'
  ext i
  rw [coeff_map,coeff_zero]
  by_cases hle : i≤d
  · let idx : Fin (d+1) := ⟨i,by omega⟩
    have hh := hzero idx
    change φ (W idx)=0 at hh
    rw [←he,hW] at hh
    exact hh
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hle),map_zero]
end DotFaltIncidence
end

-- FaltReciprocalResidualFamilyExact
section
open Polynomial
open scoped BigOperators
namespace DotFaltIncidence
open DotFaltReciprocity
theorem reciprocal_residual_coefficient_family_exact (g A B : ℕ) (hg : 0<g) (c : ℚ) (hc : c≠0) :
    ∃ d : ℕ, ∃ W : Fin (d+1) → MvPolynomial (RecipFamilyVars A B) ℚ,
      (∀ (K : Type) [Field K] [CharZero K] (x : RecipFamilyVars A B → K),
        MvPolynomial.aeval x (recipFamilyCurve g A B c)=0 →
        let u := x (Sum.inl false)
        let v := x (Sum.inl true)
        let a : K[X] := ∑ i : Fin (A+1), monomial i.val (x (Sum.inr (Sum.inl i)))
        let b : K[X] := ∑ i : Fin (B+1), monomial i.val (x (Sum.inr (Sum.inr i)))
        let q : (K[X])[X] := C (C v)+C (X:K[X])*(X-C (C u))
        ∃ r : (K[X])[X], r.Monic ∧
          C (C ((c:K)⁻¹))*((X+C (C (c:K))*X^(2*g+2))-q^2)=(X-C (C u))*r ∧
          let P := Algebra.norm (K[X]) (AdjoinRoot.mk r (a.map C+b.map C*q))
          P.natDegree≤d ∧ ∀ i : Fin (d+1), P.coeff i.val=MvPolynomial.aeval x (W i)) ∧
      ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
        (x : RecipFamilyVars A B → K),
        MvPolynomial.aeval x (recipFamilyCurve g A B c)=0 →
        (∀ i, MvPolynomial.aeval x (W i)=0) →
        ∀ j : Fin (A+1) ⊕ Fin (B+1), x (Sum.inr j)=0 := by
  classical
  let σ := RecipFamilyVars A B
  let P := MvPolynomial σ ℚ
  let D := recipFamilyCurve g A B c
  let I : Ideal P := Ideal.span ({D}:Set P)
  let R := P ⧸ I
  let π : P →+* R := Ideal.Quotient.mk I
  have hD₀ : MvPolynomial.aeval (fun _ : σ => (0:ℚ)) D=0 := by
    simp [D,recipFamilyCurve,zero_pow (show 2*g+2≠0 by omega)]
  let e₀ : R →+* ℚ := Ideal.Quotient.lift I
    ((MvPolynomial.aeval (fun _ : σ => (0:ℚ))).toRingHom)
    (Ideal.span_le.mpr (by
      intro p hp
      have hp' : p=D := Set.mem_singleton_iff.mp hp
      subst p
      exact RingHom.mem_ker.mpr hD₀))
  letI : Nontrivial R := e₀.domain_nontrivial
  let u := π (MvPolynomial.X (Sum.inl false))
  let v := π (MvPolynomial.X (Sum.inl true))
  let a : R[X] := ∑ i : Fin (A+1), monomial i.val (π (MvPolynomial.X (Sum.inr (Sum.inl i))))
  let b : R[X] := ∑ i : Fin (B+1), monomial i.val (π (MvPolynomial.X (Sum.inr (Sum.inr i))))
  let cr := π (MvPolynomial.C c)
  let ci := π (MvPolynomial.C c⁻¹)
  have hi : ci*cr=1 := by
    change π (MvPolynomial.C c⁻¹)*π (MvPolynomial.C c)=1
    rw [←map_mul,←map_mul,inv_mul_cancel₀ hc,map_one,map_one]
  have hcurve : v^2=(X+C cr*X^(2*g+2) : R[X]).eval u := by
    have hD : π D=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    dsimp only [D,recipFamilyCurve] at hD
    simp only [map_sub,map_pow,map_mul,map_add] at hD
    simpa only [eval_add,eval_mul,eval_X,eval_C,eval_pow,u,v,cr] using sub_eq_zero.mp hD
  let q : (R[X])[X] := C (C v)+C (X:R[X])*(X-C (C u))
  obtain ⟨r,hr,hrm⟩ := reciprocal_pencil_residual_ring (2*g+2) (by omega)
    (C u) (C v) (X:R[X]) (C cr) (C ci)
    (by rw [←map_mul,hi,map_one])
    (by simpa only [eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow] using congrArg (C : R →+* R[X]) hcurve)
  let det: R[X] := Algebra.norm (R[X]) (AdjoinRoot.mk r (a.map C+b.map C*q))
  let d := det.natDegree
  choose W hW using (fun i : Fin (d+1) =>
    Ideal.Quotient.mk_surjective (I := I) (det.coeff i.val))
  refine ⟨d,W,?_,?_⟩
  · intro K _ _ x hx
    intro u' v' a' b' q'
    let φ := (MvPolynomial.aeval x : P →ₐ[ℚ] K)
    let e : R →+* K := Ideal.Quotient.lift I φ.toRingHom
      (Ideal.span_le.mpr (by intro f hf; have hfe : f=D := Set.mem_singleton_iff.mp hf; subst f; exact RingHom.mem_ker.mpr hx))
    have he (F : P) : e (π F)=φ F := rfl
    have heu : e u=u' := by rw [he,MvPolynomial.aeval_X]
    have hev : e v=v' := by rw [he,MvPolynomial.aeval_X]
    have hec : e cr=(c:K) := by rw [he,MvPolynomial.aeval_C]; rfl
    have hei : e ci=(c:K)⁻¹ := by rw [he,MvPolynomial.aeval_C]; exact map_inv₀ (algebraMap ℚ K) _
    let E := Polynomial.mapRingHom e
    have hEC (z : R) : E (C z)=C (e z) := Polynomial.map_C e
    have hEX : E (X:R[X])=X := Polynomial.map_X e
    have hEMap (f : R[X]) : (f.map C).map E=(f.map e).map C := by
      ext i
      simp only [coeff_map,hEC]
    have hEmonomial (n : ℕ) (z : R) : (monomial n z).map e=monomial n (e z) := Polynomial.map_monomial e
    have hEa : a.map e=a' := by
      change (∑ i : Fin (A+1), monomial i.val (π (MvPolynomial.X (Sum.inr (Sum.inl i))))).map e=_
      simp only [Polynomial.map_sum,hEmonomial,he,φ,MvPolynomial.aeval_X,a']
    have hEb : b.map e=b' := by
      change (∑ i : Fin (B+1), monomial i.val (π (MvPolynomial.X (Sum.inr (Sum.inr i))))).map e=_
      simp only [Polynomial.map_sum,hEmonomial,he,φ,MvPolynomial.aeval_X,b']
    have hEq : q.map E=q' := by
      simp only [q,q',Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,
        Polynomial.map_C,hEC,hEX,heu,hev]
    have hr' := congrArg (Polynomial.map E) hr
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_C,Polynomial.map_X,hEC,hEX,heu,hev,hec,hei] at hr'
    change C (C ((c:K)⁻¹))*((X+C (C (c:K))*X^(2*g+2))-q'^2)=(X-C (C u'))*(r.map E) at hr'
    refine ⟨r.map E,hrm.map E,hr',?_⟩
    have hP : Algebra.norm (K[X]) (AdjoinRoot.mk (r.map E) (a'.map C+b'.map C*q'))=det.map e := by
      have hh := map_norm_mk_ring E r (a.map C+b.map C*q) hrm
      simp only [Polynomial.map_add,Polynomial.map_mul,hEMap,hEa,hEb,hEq] at hh
      exact hh.symm
    rw [hP]
    refine ⟨natDegree_map_le,fun i => ?_⟩
    rw [coeff_map,←hW i,he]
  intro K _ _ _ x hx hzero j
  let φ := (MvPolynomial.aeval x : P →ₐ[ℚ] K)
  let e : R →+* K := Ideal.Quotient.lift I φ.toRingHom
    (Ideal.span_le.mpr (by
      intro f hf
      have hfe : f=D := Set.mem_singleton_iff.mp hf
      subst f
      exact RingHom.mem_ker.mpr hx))
  have he (F : P) : e (π F)=φ F := rfl
  have heu : e u=x (Sum.inl false) := by rw [he,MvPolynomial.aeval_X]
  have hev : e v=x (Sum.inl true) := by rw [he,MvPolynomial.aeval_X]
  have hec : e cr=(c:K) := by rw [he,MvPolynomial.aeval_C]; rfl
  have hsm : let f : K[X] := X+C (e cr)*X^(2*g+2)
      (2:K)*e v≠0 ∨ f.derivative.eval (e u)≠0 := by
    have h := congrArg e hcurve
    have heq : (e v)^2=(X+C (e cr)*X^(2*g+2) : K[X]).eval (e u) := by
      simpa only [eval_add,eval_mul,eval_X,eval_C,eval_pow,map_add,map_mul,map_pow] using h
    exact reciprocal_pencil_smooth_residue g (e cr) (e u) (e v) two_ne_zero (by exact_mod_cast (show 2*g+1≠0 by omega)) heq
  by_contra hj
  have hsec : a.map e≠0 ∨ b.map e≠0 := by
    rcases j with i | i
    · left
      intro hz
      have h := congrArg (fun P : K[X] => P.coeff i.val) hz
      rw [coeff_map,coeff_zero] at h
      have hh : a.coeff i.val=π (MvPolynomial.X (Sum.inr (Sum.inl i))) := by
        dsimp only [a]
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          have hne : i.val≠j.val := fun he => hj (Fin.ext he.symm)
          simp [coeff_monomial,hne,Ne.symm hne]
        · simp
      exact hj (by rwa [hh,he,MvPolynomial.aeval_X] at h)
    · right
      intro hz
      have h := congrArg (fun P : K[X] => P.coeff i.val) hz
      rw [coeff_map,coeff_zero] at h
      have hh : b.coeff i.val=π (MvPolynomial.X (Sum.inr (Sum.inr i))) := by
        dsimp only [b]
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          have hne : i.val≠j.val := fun he => hj (Fin.ext he.symm)
          simp [coeff_monomial,hne,Ne.symm hne]
        · simp
      exact hj (by rwa [hh,he,MvPolynomial.aeval_X] at h)
  have hn := reciprocal_universal_residue_determinant e (RingHom.id K)
    (2*g+2) (by omega) u v cr ci hi a b hcurve hsm (by simpa only [RingHom.id_comp] using hsec)
  obtain ⟨r',hr',_,hprim⟩ := hn
  have hrEq : r'=r := (monic_X_sub_C (C u)).isRegular.left (hr'.symm.trans hr)
  have hprim' : det.map e≠0 := by subst r'; exact hprim
  apply hprim'
  ext i
  rw [coeff_map,coeff_zero]
  by_cases hle : i≤d
  · let idx : Fin (d+1) := ⟨i,by omega⟩
    have hh := hzero idx
    change φ (W idx)=0 at hh
    rw [←he,hW] at hh
    exact hh
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hle),map_zero]
end DotFaltIncidence
end

-- FaltAffineResidualFamilyExact
section
open Polynomial
open scoped BigOperators
namespace DotFaltIncidence
open DotFaltReciprocity
noncomputable def affineFamilyCurve (g A B : ℕ) (c : ℚ) :
    MvPolynomial (RecipFamilyVars A B) ℚ :=
  MvPolynomial.X (Sum.inl true)^2-
    (MvPolynomial.X (Sum.inl false)^(2*g+1)+MvPolynomial.C c)
theorem affine_residual_coefficient_family_exact (g A B : ℕ) (hg : 0<g) (c : ℚ) (hc : c≠0) :
    ∃ d : ℕ, ∃ W : Fin (d+1) → MvPolynomial (RecipFamilyVars A B) ℚ,
      (∀ (K : Type) [Field K] [CharZero K] (x : RecipFamilyVars A B → K),
        MvPolynomial.aeval x (affineFamilyCurve g A B c)=0 →
        let u := x (Sum.inl false)
        let v := x (Sum.inl true)
        let a : K[X] := ∑ i : Fin (A+1), monomial i.val (x (Sum.inr (Sum.inl i)))
        let b : K[X] := ∑ i : Fin (B+1), monomial i.val (x (Sum.inr (Sum.inr i)))
        let q : (K[X])[X] := C (C v)+(X-C (C u))*(X^g+C (X:K[X]))
        ∃ r : (K[X])[X], r.Monic ∧
          q^2-(X^(2*g+1)+C (C (c:K)))=(X-C (C u))*r ∧
          let P := Algebra.norm (K[X]) (AdjoinRoot.mk r (a.map C+b.map C*q))
          P.natDegree≤d ∧ ∀ i : Fin (d+1), P.coeff i.val=MvPolynomial.aeval x (W i)) ∧
      ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
        (x : RecipFamilyVars A B → K),
        MvPolynomial.aeval x (affineFamilyCurve g A B c)=0 →
        (∀ i, MvPolynomial.aeval x (W i)=0) →
        ∀ j : Fin (A+1) ⊕ Fin (B+1), x (Sum.inr j)=0 := by
  classical
  let σ := RecipFamilyVars A B
  let P := MvPolynomial σ ℚ
  let D := affineFamilyCurve g A B c
  let I : Ideal P := Ideal.span ({D}:Set P)
  let R := P ⧸ I
  let π : P →+* R := Ideal.Quotient.mk I
  obtain ⟨b₀,hb₀⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) c) (n:=2) (by decide)
  let x₀ : σ → AlgebraicClosure ℚ := fun i => if i=Sum.inl true then b₀ else 0
  have hD₀ : MvPolynomial.aeval x₀ D=0 := by
    have hf : (Sum.inl false:σ)≠Sum.inl true := fun h => Bool.noConfusion (Sum.inl.inj h)
    simp [D,affineFamilyCurve,x₀,hf,hb₀,zero_pow (show 2*g+1≠0 by omega)]
  let e₀ : R →+* AlgebraicClosure ℚ := Ideal.Quotient.lift I
    ((MvPolynomial.aeval x₀).toRingHom)
    (Ideal.span_le.mpr (by
      intro p hp
      have hp' : p=D := Set.mem_singleton_iff.mp hp
      subst p
      exact RingHom.mem_ker.mpr hD₀))
  letI : Nontrivial R := e₀.domain_nontrivial
  let u := π (MvPolynomial.X (Sum.inl false))
  let v := π (MvPolynomial.X (Sum.inl true))
  let a : R[X] := ∑ i : Fin (A+1), monomial i.val (π (MvPolynomial.X (Sum.inr (Sum.inl i))))
  let b : R[X] := ∑ i : Fin (B+1), monomial i.val (π (MvPolynomial.X (Sum.inr (Sum.inr i))))
  let cr := π (MvPolynomial.C c)
  have hcurve : v^2=(X^(2*g+1)+C cr : R[X]).eval u := by
    have hD : π D=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    dsimp only [D,affineFamilyCurve] at hD
    simp only [map_sub,map_pow,map_mul,map_add] at hD
    simpa only [eval_add,eval_mul,eval_X,eval_C,eval_pow,u,v,cr] using sub_eq_zero.mp hD
  let q : (R[X])[X] := C (C v)+(X-C (C u))*(X^g+C (X:R[X]))
  obtain ⟨r,hr,hrm⟩ := high_pencil_residual_ring g hg (C u) (C v) (X:R[X]) (C cr)
    (by simpa only [eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow] using congrArg (C : R →+* R[X]) hcurve)
  let det: R[X] := Algebra.norm (R[X]) (AdjoinRoot.mk r (a.map C+b.map C*q))
  let d := det.natDegree
  choose W hW using (fun i : Fin (d+1) =>
    Ideal.Quotient.mk_surjective (I := I) (det.coeff i.val))
  refine ⟨d,W,?_,?_⟩
  · intro K _ _ x hx
    intro u' v' a' b' q'
    let φ := (MvPolynomial.aeval x : P →ₐ[ℚ] K)
    let e : R →+* K := Ideal.Quotient.lift I φ.toRingHom
      (Ideal.span_le.mpr (by intro f hf; have hfe : f=D := Set.mem_singleton_iff.mp hf; subst f; exact RingHom.mem_ker.mpr hx))
    have he (F : P) : e (π F)=φ F := rfl
    have heu : e u=u' := by rw [he,MvPolynomial.aeval_X]
    have hev : e v=v' := by rw [he,MvPolynomial.aeval_X]
    have hec : e cr=(c:K) := by rw [he,MvPolynomial.aeval_C]; rfl
    let E := Polynomial.mapRingHom e
    have hEC (z : R) : E (C z)=C (e z) := Polynomial.map_C e
    have hEX : E (X:R[X])=X := Polynomial.map_X e
    have hEMap (f : R[X]) : (f.map C).map E=(f.map e).map C := by
      ext i
      simp only [coeff_map,hEC]
    have hEmonomial (n : ℕ) (z : R) : (monomial n z).map e=monomial n (e z) := Polynomial.map_monomial e
    have hEa : a.map e=a' := by
      change (∑ i : Fin (A+1), monomial i.val (π (MvPolynomial.X (Sum.inr (Sum.inl i))))).map e=_
      simp only [Polynomial.map_sum,hEmonomial,he,φ,MvPolynomial.aeval_X,a']
    have hEb : b.map e=b' := by
      change (∑ i : Fin (B+1), monomial i.val (π (MvPolynomial.X (Sum.inr (Sum.inr i))))).map e=_
      simp only [Polynomial.map_sum,hEmonomial,he,φ,MvPolynomial.aeval_X,b']
    have hEq : q.map E=q' := by
      simp only [q,q',Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,
        Polynomial.map_C,Polynomial.map_pow,hEC,hEX,heu,hev]
    have hr' := congrArg (Polynomial.map E) hr
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_C,Polynomial.map_X,hEC,hEX,heu,hev,hec] at hr'
    change q'^2-(X^(2*g+1)+C (C (c:K)))=(X-C (C u'))*(r.map E) at hr'
    refine ⟨r.map E,hrm.map E,hr',?_⟩
    have hP : Algebra.norm (K[X]) (AdjoinRoot.mk (r.map E) (a'.map C+b'.map C*q'))=det.map e := by
      have hh := map_norm_mk_ring E r (a.map C+b.map C*q) hrm
      simp only [Polynomial.map_add,Polynomial.map_mul,hEMap,hEa,hEb,hEq] at hh
      exact hh.symm
    rw [hP]
    refine ⟨natDegree_map_le,fun i => ?_⟩
    rw [coeff_map,←hW i,he]
  intro K _ _ _ x hx hzero j
  let φ := (MvPolynomial.aeval x : P →ₐ[ℚ] K)
  let e : R →+* K := Ideal.Quotient.lift I φ.toRingHom
    (Ideal.span_le.mpr (by
      intro f hf
      have hfe : f=D := Set.mem_singleton_iff.mp hf
      subst f
      exact RingHom.mem_ker.mpr hx))
  have he (F : P) : e (π F)=φ F := rfl
  have heu : e u=x (Sum.inl false) := by rw [he,MvPolynomial.aeval_X]
  have hev : e v=x (Sum.inl true) := by rw [he,MvPolynomial.aeval_X]
  have hec : e cr=(c:K) := by rw [he,MvPolynomial.aeval_C]; rfl
  have hsm : let f : K[X] := X^(2*g+1)+C (e cr)
      (2:K)*e v≠0 ∨ f.derivative.eval (e u)≠0 := by
    have h := congrArg e hcurve
    have heq : (e v)^2=(X^(2*g+1)+C (e cr) : K[X]).eval (e u) := by
      simpa only [eval_add,eval_mul,eval_X,eval_C,eval_pow,map_add,map_mul,map_pow] using h
    exact affine_pencil_smooth_residue g (e cr) (e u) (e v)
      (by rw [hec]; exact_mod_cast hc) two_ne_zero (by exact_mod_cast (show 2*g+1≠0 by omega)) heq
  by_contra hj
  have hsec : a.map e≠0 ∨ b.map e≠0 := by
    rcases j with i | i
    · left
      intro hz
      have h := congrArg (fun P : K[X] => P.coeff i.val) hz
      rw [coeff_map,coeff_zero] at h
      have hh : a.coeff i.val=π (MvPolynomial.X (Sum.inr (Sum.inl i))) := by
        dsimp only [a]
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          have hne : i.val≠j.val := fun he => hj (Fin.ext he.symm)
          simp [coeff_monomial,hne,Ne.symm hne]
        · simp
      exact hj (by rwa [hh,he,MvPolynomial.aeval_X] at h)
    · right
      intro hz
      have h := congrArg (fun P : K[X] => P.coeff i.val) hz
      rw [coeff_map,coeff_zero] at h
      have hh : b.coeff i.val=π (MvPolynomial.X (Sum.inr (Sum.inr i))) := by
        dsimp only [b]
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          have hne : i.val≠j.val := fun he => hj (Fin.ext he.symm)
          simp [coeff_monomial,hne,Ne.symm hne]
        · simp
      exact hj (by rwa [hh,he,MvPolynomial.aeval_X] at h)
  have hsec' := affine_section_norm_ne_zero g (e cr) (a.map e) (b.map e) hsec
  have hn := affine_universal_residue_determinant e (RingHom.id K) g hg u v cr a b hcurve hsm
    (by simpa only [RingHom.id_comp,RingHom.id_apply] using hsec')
  obtain ⟨r',hr',_,hprim⟩ := hn
  have hrEq : r'=r := (monic_X_sub_C (C u)).isRegular.left (hr'.symm.trans hr)
  have hprim' : det.map e≠0 := by subst r'; exact hprim
  apply hprim'
  ext i
  rw [coeff_map,coeff_zero]
  by_cases hle : i≤d
  · let idx : Fin (d+1) := ⟨i,by omega⟩
    have hh := hzero idx
    change φ (W idx)=0 at hh
    rw [←he,hW] at hh
    exact hh
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hle),map_zero]
end DotFaltIncidence
end
