import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk031

-- FaltActualPrincipalDetPositiveRatio
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity
theorem arch_actual_affine_principal_det_positive_ratio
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
      ∃ U : ℝ, 0<U ∧ T.mahlerMeasure=‖A.eval x+B.eval x*y‖*U ∧ |Real.log U|≤E := by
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
  exact ⟨R.mahlerMeasure,hl₀.trans_le hLower,hExtract,log_abs_le_of_pos_bounds l₀ U₀ R.mahlerMeasure hl₀ hLower hUpper⟩
theorem arch_actual_reciprocal_principal_det_positive_ratio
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
      ∃ U : ℝ, 0<U ∧ T.mahlerMeasure=‖A.eval x+B.eval x*y‖*U ∧ |Real.log U|≤E := by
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
  exact ⟨R.mahlerMeasure,hl₀.trans_le hLower,hExtract,log_abs_le_of_pos_bounds l₀ U₀ R.mahlerMeasure hl₀ hLower hUpper⟩
theorem normed_actual_affine_principal_det_positive_ratio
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
      ∃ U : ℝ, 0<U ∧ (T.gaussNorm (normRingSeminorm K) 1)=‖A.eval x+B.eval x*y‖*U ∧ |Real.log U|≤E := by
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
  exact ⟨(R.gaussNorm (normRingSeminorm K) 1),hl.trans_le hlo,hExtract,log_abs_le_of_pos_bounds l U (R.gaussNorm (normRingSeminorm K) 1) hl hlo hhi⟩
theorem normed_actual_reciprocal_principal_det_positive_ratio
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
      ∃ U : ℝ, 0<U ∧ (T.gaussNorm (normRingSeminorm K) 1)=‖A.eval x+B.eval x*y‖*U ∧ |Real.log U|≤E := by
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
  exact ⟨(R.gaussNorm (normRingSeminorm K) 1),hl.trans_le hlo,hExtract,log_abs_le_of_pos_bounds l U (R.gaussNorm (normRingSeminorm K) 1) hl hlo hhi⟩
end DotFaltIncidence
end

-- FaltFullPencilCanonicalOrdinate
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem param_principal_product_congr_on_roots (N V W : K[X]) (q : (K[X])[X])
    (h : ∀ z∈N.roots,V.eval z=W.eval z) :
    paramPrincipalProduct N V q=paramPrincipalProduct N W q := by
  unfold paramPrincipalProduct
  congr 1
  exact Multiset.map_congr rfl (fun z hz => by rw [h z hz])
theorem align_full_pencil_ordinate (A B f : K[X]) (hcop : IsCoprime A B)
    (q r : (K[X])[X]) (V : K[X])
    (hN : A^2-B^2*f≠0)
    (hV : ∀ z : K,(A^2-B^2*f).eval z=0 → B.eval z≠0 ∧ V.eval z=A.eval z/B.eval z) :
    let N := A^2-B^2*f
    ∃ W : K[X], N∣f-W^2 ∧
      (∀ z : K,N.eval z=0 → B.eval z≠0 ∧ W.eval z=A.eval z/B.eval z) ∧
      paramPrincipalProduct N V q=paramPrincipalProduct N W q ∧
      paramPrincipalProduct N V r=paramPrincipalProduct N W r := by
  intro N
  obtain ⟨W,hW,he,_⟩ := principal_span_norm_compatible_ordinate A B f hcop
  refine ⟨W,hW,he,?_⟩
  have h z (hz : z∈N.roots) : V.eval z=W.eval z :=
    (hV z ((mem_roots hN).mp hz)).2.trans (he z ((mem_roots hN).mp hz)).2.symm
  exact ⟨param_principal_product_congr_on_roots N V W q h,
    param_principal_product_congr_on_roots N V W r h⟩
theorem section_value_ne_zero_excludes_full_tags
    (D N A B V : K[X]) (y : K → K) (a b : K) (e : ℕ)
    (hN : N≠0) (hD : D≠0)
    (hV : ∀ z : K,N.eval z=0 → B.eval z≠0 ∧ V.eval z=A.eval z/B.eval z)
    (hNZ : (D*A).eval a+(D*B).eval a*b≠0) :
    ∀ t∈cappedFullSupport D N e,fullPencilPoint V y t≠some (a,b) := by
  intro t ht h
  rcases t with _ | (z | ⟨z,bo⟩)
  · simp [fullPencilPoint] at h
  · have hz : z∈N.roots := by simpa [cappedFullSupport,Multiset.mem_replicate] using ht
    have h' : (z,-(V.eval z))=(a,b) := Option.some.inj h
    have he := hV z ((mem_roots hN).mp hz)
    apply hNZ
    have hxa : z=a := congrArg Prod.fst h'
    have hyb : -(V.eval z)=b := congrArg Prod.snd h'
    rw [←hxa,←hyb,eval_mul,eval_mul,he.2]
    field_simp [he.1]
    <;> ring
  · cases bo
    · have hz : z∈D.roots := by simpa [cappedFullSupport,Multiset.mem_replicate] using ht
      have h' : (z,y z)=(a,b) := Option.some.inj h
      have hxa : z=a := congrArg Prod.fst h'
      rw [←hxa,eval_mul,eval_mul,(mem_roots hD).mp hz,zero_mul,zero_mul,
        zero_mul,add_zero] at hNZ
      exact hNZ rfl
    · have hz : z∈D.roots := by simpa [cappedFullSupport,Multiset.mem_replicate] using ht
      have h' : (z,-(y z))=(a,b) := Option.some.inj h
      have hxa : z=a := congrArg Prod.fst h'
      rw [←hxa,eval_mul,eval_mul,(mem_roots hD).mp hz,zero_mul,zero_mul,
        zero_mul,add_zero] at hNZ
      exact hNZ rfl
end DotFaltReciprocity
end

-- FaltSharedArchAffineFullSection
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
theorem arch_affine_full_section_shared_cutoff (g k : ℕ) (hg : 0<g) (c : ℚ) (hc : c≠0) :
    let T := sharedArchSectionCutoff g c hc
    ∃ E : ℝ, 1≤T ∧ 0≤E ∧ ∀ (a b : ℂ) (D A B : ℂ[X]) (y : ℂ → ℂ),
    ‖a‖≤T → b^2=a^(2*g+1)+(c:ℂ) → D≠0 → B≠0 → IsCoprime A B →
    let f : ℂ[X] := X^(2*g+1)+C (c:ℂ)
    let N := A^2-B^2*f
    N≠0 → 2*D.natDegree+N.natDegree≤2*k →
    (∀ z∈D.roots,y z^2=f.eval z) →
    (D*A).natDegree≤k → (D*B).natDegree≤k-(g+1) →
    (∀ i,‖(D*A).coeff i‖≤1) → (∀ i,‖(D*B).coeff i‖≤1) →
    ((∃ i,(D*A).coeff i=1) ∨ (∃ i,(D*B).coeff i=1)) →
    (D*A).eval a+(D*B).eval a*b≠0 →
    ∃ W : ℂ[X], N∣f-W^2 ∧
      (∀ z : ℂ,N.eval z=0 → B.eval z≠0 ∧ W.eval z=A.eval z/B.eval z) ∧
      let e := 2*k-(2*D.natDegree+N.natDegree)
      let δ := fun t => (fullPencilPoint W y t).elim (graphDistanceToInfinity g a b)
        (fun P => localProjectiveGraphDistance g a b P.1 P.2)
      |Real.log ((cappedFullSupport D N e).map δ).prod-
        Real.log ‖(D*A).eval a+(D*B).eval a*b‖|≤E := by
  intro T
  have hcC : (c:ℂ)≠0 := by exact_mod_cast hc
  obtain ⟨E₀,hT,hE₀,hSection⟩ := Classical.choose_spec (arch_full_section_comparison g (c:ℂ) hcC)
  change 1≤T at hT
  let M := 1+T^(2*g+1)+‖(c:ℂ)‖+T
  have hp : 0≤T^(2*g+1) := pow_nonneg (zero_le_one.trans hT) _
  have hn : 0≤‖(c:ℂ)‖ := norm_nonneg _
  have hM : 1≤M := by dsimp [M]; linarith only [hT,hp,hn]
  have hTM : T≤M := by dsimp [M]; linarith only [hp,hn]
  obtain ⟨E₁,hE₁,hDet⟩ := arch_actual_affine_principal_det_positive_ratio g k (k-(g+1)) hg c hc M hM
  obtain ⟨E₂,hE₂,hRef⟩ := arch_actual_reference_det_log_bound g k (k-(g+1)) c
  refine ⟨2*(k:ℝ)*E₀+E₁+E₂,hT,by positivity,?_⟩
  intro a b D A B y ha hab hD hB hcop f N hN hcap hy hAdeg hBdeg hA hB' hu hNZ
  let e := 2*k-(2*D.natDegree+N.natDegree)
  let q : (ℂ[X])[X] := C (C b)+(X-C (C a))*(X^g+C (X:ℂ[X]))
  let r : (ℂ[X])[X] := X^(g+1)+C (X:ℂ[X])
  let ff : (ℂ[X])[X] := X^(2*g+1)+C (C (c:ℂ))
  let Dt := Algebra.norm (ℂ[X]) (AdjoinRoot.mk (q^2-ff) ((D*A).map C+(D*B).map C*q))
  let Dr := Algebra.norm (ℂ[X]) (AdjoinRoot.mk (r^2-ff) ((D*A).map C+(D*B).map C*r))
  have hf : f.map C=ff := by simp [f,ff]
  obtain ⟨V,hV,hrec⟩ := affine_param_reciprocity_with_content g hg (c:ℂ) a b A B D
    hB hcop (IsAlgClosed.splits _) hN (IsAlgClosed.splits _)
  change Dt*(paramScalarProduct D (r^2-ff)*paramPrincipalProduct N V r) =
    Dr*(paramScalarProduct D (q^2-ff)*paramPrincipalProduct N V q) at hrec
  obtain ⟨W,hW,hWV,hq,hr⟩ := align_full_pencil_ordinate A B f hcop q r V hN hV
  rw [hq,hr] at hrec
  refine ⟨W,hW,hWV,?_⟩
  have hb : ‖b‖≤M := (arch_affine_ordinate_bounded g (c:ℂ) a b T hT ha hab).trans
    (le_add_of_nonneg_right (zero_le_one.trans hT))
  obtain ⟨R,hR,hDt,hRerr⟩ := hDet a b (D*A) (D*B) (ha.trans hTM) hb
    hAdeg hBdeg hA hB' hu hab hNZ
  obtain ⟨hDr,hDrerr⟩ := hRef (D*A) (D*B) hAdeg hBdeg hA hB' hu
  have hcard : (cappedFullSupport D N e).card=2*k :=
    capped_full_support_card D N k (IsAlgClosed.splits _) (IsAlgClosed.splits _) hcap
  have hsep := section_value_ne_zero_excludes_full_tags D N A B W y a b e hN hD hWV hNZ
  have hi := hSection a b D N W y k e 1 Dt Dr ‖(D*A).eval a+(D*B).eval a*b‖ R
    hab hN hW hy hcard hsep (norm_pos_iff.mpr hNZ) hR (by simp) hDr hDt
  have hrec' : (1:ℂ[X])*Dt*
      (paramScalarProduct D (r^2-f.map C)*paramPrincipalProduct N W r) =
      Dr*((actualArchInfinityFactor g T a b)^e*
        (paramScalarProduct D ((fullArchPencil g T a b)^2-f.map C)*
          paramPrincipalProduct N W (fullArchPencil g T a b))) := by
    simp only [actualArchInfinityFactor,fullArchPencil,if_pos ha,hf,one_pow,one_mul]
    exact hrec
  have j := hi hrec'
  dsimp only at j
  rw [mahlerMeasure_one,Real.log_one,sub_zero] at j
  exact j.trans (by linarith only [hRerr,hDrerr])
end DotFaltIncidence
end

-- FaltReciprocalActualDetAdapter
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity
variable {K : Type*} [Field K]
theorem reciprocal_full_relation_matches_determinant (g : ℕ) (c a b : K) :
    let α : K[X] := C b-C a*X
    let q : (K[X])[X] := C α*X^(g+1)+C (X:K[X])*X^g
    let f : (K[X])[X] := X^(2*g+1)+C (C c)
    let V : (K[X])[X] := C (C b)+C (X:K[X])*(X-C (C a))
    C (C ((-c)⁻¹))*(q^2-f).reflect (2*g+2) =
      C (C c⁻¹)*((X+C (C c)*X^(2*g+2))-V^2) := by
  intro α q f V
  let W : (K[X])[X] := C α+C (X:K[X])*X
  have hG := high_reciprocal_line_reflect_ring g (C c) α (X:K[X])
  change (q^2-f).reflect (2*g+2)=W^2-(X+C (C c)*X^(2*g+2)) at hG
  have hW : W=V := by
    dsimp only [W,α,V]
    simp only [map_sub,map_mul]
    ring
  rw [hG,hW,inv_neg,map_neg,map_neg]
  ring
theorem reciprocal_full_section_matches_determinant (g k : ℕ) (a b : K) (A B : K[X]) :
    let V : (K[X])[X] := C (C b)+C (X:K[X])*(X-C (C a))
    (A.map C).reflect k+(B.map C).reflect (k-(g+1))*(C (C b-C a*X)+C (X:K[X])*X) =
      (A.reflect k).map C+(B.reflect (k-(g+1))).map C*V := by
  intro V
  have hV : C (C b-C a*X)+C (X:K[X])*X=V := by
    dsimp only [V]
    simp only [map_sub,map_mul]
    ring
  simp only [hV,reflect_map]
theorem normalized_pair_reflect_bounds {F : Type*} [NormedField F] (j k : ℕ)
    (A B : F[X]) (hAd : A.natDegree≤j) (hBd : B.natDegree≤k)
    (hA : ∀ i,‖A.coeff i‖≤1) (hB : ∀ i,‖B.coeff i‖≤1)
    (hU : (∃ i,A.coeff i=1) ∨ (∃ i,B.coeff i=1)) :
    (A.reflect j).natDegree≤j ∧ (B.reflect k).natDegree≤k ∧
      (∀ i,‖(A.reflect j).coeff i‖≤1) ∧ (∀ i,‖(B.reflect k).coeff i‖≤1) ∧
      ((∃ i,(A.reflect j).coeff i=1) ∨ (∃ i,(B.reflect k).coeff i=1)) := by
  refine ⟨natDegree_reflect_le.trans (max_le le_rfl hAd),
    natDegree_reflect_le.trans (max_le le_rfl hBd),?_,?_,?_⟩
  · intro i
    rw [coeff_reflect]
    exact hA _
  · intro i
    rw [coeff_reflect]
    exact hB _
  · rcases hU with ⟨i,hi⟩ | ⟨i,hi⟩
    · exact Or.inl ⟨revAt j i,by rwa [coeff_reflect,revAt_invol]⟩
    · exact Or.inr ⟨revAt k i,by rwa [coeff_reflect,revAt_invol]⟩
end DotFaltIncidence
end

-- FaltSharedArchReciprocalFullSection
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
theorem arch_reciprocal_full_section_shared_cutoff (g k : ℕ) (hg : 0<g) (c : ℚ) (hc : c≠0) :
    let T := sharedArchSectionCutoff g c hc
    ∃ E : ℝ, 1≤T ∧ 0≤E ∧ ∀ (a b : ℂ) (D A B : ℂ[X]) (y : ℂ → ℂ),
    g+1≤k → T<‖a‖ → b^2=a^(2*g+1)+(c:ℂ) → D≠0 → B≠0 → IsCoprime A B →
    let f : ℂ[X] := X^(2*g+1)+C (c:ℂ)
    let N := A^2-B^2*f
    N≠0 → 2*D.natDegree+N.natDegree≤2*k →
    (∀ z∈D.roots,y z^2=f.eval z) →
    (D*A).natDegree≤k → (D*B).natDegree≤k-(g+1) →
    (∀ i,‖(D*A).coeff i‖≤1) → (∀ i,‖(D*B).coeff i‖≤1) →
    ((∃ i,(D*A).coeff i=1) ∨ (∃ i,(D*B).coeff i=1)) →
    (D*A).eval a+(D*B).eval a*b≠0 →
    ∃ W : ℂ[X], N∣f-W^2 ∧
      (∀ z : ℂ,N.eval z=0 → B.eval z≠0 ∧ W.eval z=A.eval z/B.eval z) ∧
      let e := 2*k-(2*D.natDegree+N.natDegree)
      let δ := fun t => (fullPencilPoint W y t).elim (graphDistanceToInfinity g a b)
        (fun P => localProjectiveGraphDistance g a b P.1 P.2)
      |Real.log ((cappedFullSupport D N e).map δ).prod-
        Real.log ‖((D*A).reflect k).eval a⁻¹+
          ((D*B).reflect (k-(g+1))).eval a⁻¹*((a⁻¹)^(g+1)*b)‖-
        Real.log (‖(c:ℂ)‖^k)|≤E := by
  intro T
  have hcC : (c:ℂ)≠0 := by exact_mod_cast hc
  obtain ⟨E₀,hT,hE₀,hSection⟩ := Classical.choose_spec (arch_full_section_comparison g (c:ℂ) hcC)
  change 1≤T at hT
  let M := 1+‖(c:ℂ)‖
  have hM : 1≤M := by dsimp [M]; linarith only [norm_nonneg (c:ℂ)]
  obtain ⟨E₁,hE₁,hDet⟩ := arch_actual_reciprocal_principal_det_positive_ratio
    g k (k-(g+1)) hg c hc M hM
  obtain ⟨E₂,hE₂,hRef⟩ := arch_actual_reference_det_log_bound g k (k-(g+1)) c
  refine ⟨2*(k:ℝ)*E₀+E₁+E₂,hT,by positivity,?_⟩
  intro a b D A B y hgk ha hab hD hB hcop f N hN hcap hy hAdeg hBdeg hA hB' hu hNZ
  let e := 2*k-(2*D.natDegree+N.natDegree)
  let u := a⁻¹
  let v := u^(g+1)*b
  have ha₁ : 1<‖a‖ := hT.trans_lt ha
  have ha₀ : a≠0 := fun h => by rw [h,norm_zero] at ha₁; linarith
  have hu₀ : u≠0 := inv_ne_zero ha₀
  have hU : ‖u‖≤1 := by dsimp [u]; rw [norm_inv]; exact inv_le_one_of_one_le₀ ha₁.le
  have huv : v^2=u+(c:ℂ)*u^(2*g+2) :=
    affine_to_reciprocal_field_curve g (c:ℂ) a b ha₀ hab
  have hvM : ‖v‖≤M := by
    have hpow : ‖u‖^(2*g+2)≤1 := pow_le_one₀ (norm_nonneg _) hU
    have hm : ‖v‖^2≤M := calc
      ‖v‖^2 = ‖v^2‖ := (norm_pow _ _).symm
      _ = ‖u+(c:ℂ)*u^(2*g+2)‖ := congrArg norm huv
      _ ≤ ‖u‖+‖(c:ℂ)*u^(2*g+2)‖ := norm_add_le _ _
      _ ≤ M := by
        rw [norm_mul,norm_pow]
        exact add_le_add hU (mul_le_of_le_one_right (norm_nonneg (c:ℂ)) hpow)
    nlinarith only [hm,hM,sq_nonneg (‖v‖-1)]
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
  let α : ℂ[X] := C v-C u*X
  let q : (ℂ[X])[X] := C α*X^(g+1)+C (X:ℂ[X])*X^g
  let r : (ℂ[X])[X] := X^(g+1)+C (X:ℂ[X])
  let ff : (ℂ[X])[X] := X^(2*g+1)+C (C (c:ℂ))
  let w : (ℂ[X])[X] := C (C v)+C (X:ℂ[X])*(X-C (C u))
  let Dt := Algebra.norm (ℂ[X]) (AdjoinRoot.mk
    (C (C ((c:ℂ)⁻¹))*((X+C (C (c:ℂ))*X^(2*g+2))-w^2))
    (((D*A).reflect k).map C+((D*B).reflect (k-(g+1))).map C*w))
  let Dr := Algebra.norm (ℂ[X]) (AdjoinRoot.mk (r^2-ff) ((D*A).map C+(D*B).map C*r))
  let ev := ((D*A).reflect k).eval u+((D*B).reflect (k-(g+1))).eval u*v
  let S : ℂ[X] := C ((-(c:ℂ))^k)
  have hf : f.map C=ff := by simp [f,ff]
  have heval : ev*a^k=(D*A).eval a+(D*B).eval a*b := by
    simpa only [ev,u,v,mul_comm b ((a⁻¹)^(g+1))] using
      even_pole_section_reciprocal_eval g k hgk (D*A) (D*B) hAdeg hBdeg a b ha₀
  have hEv : ev≠0 := fun hz => hNZ (by rw [←heval,hz,zero_mul])
  obtain ⟨V,hV,hrec⟩ := reciprocal_param_reciprocity_with_content g j hg hgj (c:ℂ) u v hcC hu₀
    huv A B D hB hcop (IsAlgClosed.splits _) hAj hBj hN (IsAlgClosed.splits _) hNj
  rw [hj,he,reciprocal_full_relation_matches_determinant g (c:ℂ) u v,
    reciprocal_full_section_matches_determinant g k u v (D*A) (D*B)] at hrec
  change S*Dt*(paramScalarProduct D (r^2-ff)*paramPrincipalProduct N V r) =
    Dr*(α^e*(paramScalarProduct D (q^2-ff)*paramPrincipalProduct N V q)) at hrec
  obtain ⟨W,hW,hWV,hq,hr⟩ := align_full_pencil_ordinate A B f hcop q r V hN hV
  rw [hq,hr] at hrec
  refine ⟨W,hW,hWV,?_⟩
  obtain ⟨hAd',hBd',hA',hB'',hu'⟩ := normalized_pair_reflect_bounds k (k-(g+1))
    (D*A) (D*B) hAdeg hBdeg hA hB' hu
  obtain ⟨R,hR,hDt,hRerr⟩ := hDet u v ((D*A).reflect k) ((D*B).reflect (k-(g+1)))
    (hU.trans hM) hvM hAd' hBd' hA' hB'' hu' huv hEv
  obtain ⟨hDr,hDrerr⟩ := hRef (D*A) (D*B) hAdeg hBdeg hA hB' hu
  have hS : S.mahlerMeasure=‖(c:ℂ)‖^k := by
    change (C ((-(c:ℂ))^k)).mahlerMeasure=_
    rw [mahlerMeasure_const,norm_pow,norm_neg]
  have hspos : 0<S.mahlerMeasure := by rw [hS]; exact pow_pos (norm_pos_iff.mpr hcC) _
  have hcard : (cappedFullSupport D N e).card=2*k :=
    capped_full_support_card D N k (IsAlgClosed.splits _) (IsAlgClosed.splits _) hcap
  have hsep := section_value_ne_zero_excludes_full_tags D N A B W y a b e hN hD hWV hNZ
  have hi := hSection a b D N W y k e S Dt Dr ‖ev‖ R
    hab hN hW hy hcard hsep (norm_pos_iff.mpr hEv) hR hspos hDr hDt
  have hrec' : S*Dt*
      (paramScalarProduct D (r^2-f.map C)*paramPrincipalProduct N W r) =
      Dr*((actualArchInfinityFactor g T a b)^e*
        (paramScalarProduct D ((fullArchPencil g T a b)^2-f.map C)*
          paramPrincipalProduct N W (fullArchPencil g T a b))) := by
    simp only [actualArchInfinityFactor,fullArchPencil,if_neg (not_le.mpr ha),hf]
    change S*Dt*(paramScalarProduct D (r^2-ff)*paramPrincipalProduct N W r) =
      Dr*(α^e*(paramScalarProduct D (q^2-ff)*paramPrincipalProduct N W q))
    exact hrec
  have j := hi hrec'
  dsimp only at j
  rw [hS] at j
  exact j.trans (by linarith only [hRerr,hDrerr])
end DotFaltIncidence
end

-- FaltFiniteFullSectionComparison
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet DotFaltGraphHomogenize
theorem finite_full_section_comparison {K : Type*} [NormedField K]
    (hna : IsNonarchimedean (norm : K → ℝ)) (g : ℕ) (c : K) (hc : ‖c‖≤1) (hc₀ : c≠0) :
    let μ := unitGaussMeasure hna
    ∀ (a b : K) (D N V : K[X]) (y : K → K)
      (k e : ℕ) (S Dt Dr : K[X]) (h R : ℝ),
      b^2=a^(2*g+1)+c → N≠0 → N∣(X^(2*g+1)+C c)-V^2 →
      (∀ z∈D.roots,y z^2=(X^(2*g+1)+C c).eval z) →
      (cappedFullSupport D N e).card=2*k →
      (∀ t∈cappedFullSupport D N e,fullPencilPoint V y t≠some (a,b)) →
      0<h → 0<R → 0<μ S → 0<(μ Dr) → μ Dt=h*R →
      let f : K[X] := X^(2*g+1)+C c
      let q := fullFinitePencil g a b
      let top := actualArchInfinityFactor g 1 a b
      let r : (K[X])[X] := X^(g+1)+C (X:K[X])
      S*Dt*(paramScalarProduct D (r^2-f.map C)*paramPrincipalProduct N V r) =
        Dr*(top^e*(paramScalarProduct D (q^2-f.map C)*paramPrincipalProduct N V q)) →
      let δ := fun t => (fullPencilPoint V y t).elim (graphDistanceToInfinity g a b)
        (fun P => localProjectiveGraphDistance g a b P.1 P.2)
      |Real.log ((cappedFullSupport D N e).map δ).prod-Real.log h-Real.log (μ S)| ≤
        (2*(k:ℝ))*|Real.log ‖c‖|+|Real.log R|+|Real.log (μ Dr)| := by
  intro μ a b D N V y k e S Dt Dr h R hab hN hNV hy hcard hsep hh hR hS hDr hDt f q top r hrec δ
  let A := cappedFullSupport D N e
  let test := fullPencilPointFactor V y q top
  let ref := fullPencilPointFactor V y r 1
  have hr (i : _) (_hi : i∈A) : 0<μ (ref i) := by
    change 0<unitGaussMeasure hna (ref i)
    rw [show ref i=(fullPencilPoint V y i).elim 1 (fun P => -referenceFactor g P.1 P.2) from
      full_pencil_point_factor_reference V y g i]
    cases fullPencilPoint V y i with
    | none => simp only [Option.elim,map_one,zero_lt_one]
    | some P =>
      simp only [Option.elim,gauss_measure_apply,gauss_neg_unchanged,referenceFactor,gauss_linear_eq_max_norm,
        gauss_linear_eq_max_norm,norm_neg,norm_one]
      exact zero_lt_one.trans_le (le_max_left _ _)
  have heq : S*Dt*(A.map ref).prod=Dr*(A.map test).prod := by
    dsimp only [A,test,ref]
    rw [full_pencil_point_product D N V f y r 1 e hy,
      full_pencil_point_product D N V f y q top e hy,one_pow,one_mul]
    exact hrec
  have ht := pencil_test_positive_from_reciprocity μ
    (fun p => gaussNorm_nonneg _ _ (by norm_num)) A test ref S Dt Dr hS
    (show 0<μ Dt by rw [hDt]; exact mul_pos hh hR) hr heq
  have hd (i : _) (hi : i∈A) : 0<δ i :=
    full_pencil_tag_distance_positive g a b V y i (hsep i hi)
  have hp (i : _) (hi : i∈A) :
      |Real.log (μ (test i)/μ (ref i))-Real.log (δ i)|≤|Real.log ‖c‖| :=
    full_finite_tag_log_error hna g c a b hc hc₀ V y i hab
      (full_pencil_tag_curve g c D N V y hN hNV hy e i hi)
  have H := capped_section_log_of_multiplicative_reciprocity μ A
    test ref δ |Real.log ‖c‖| ht hr hd hp S Dt Dr h R hh hR hS hDr hDt heq
  have Hcard : (A.card:ℝ)=2*(k:ℝ) := by exact_mod_cast hcard
  rw [Hcard] at H
  exact H
end DotFaltIncidence
end

-- FaltFiniteAffineFullSectionActual
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
theorem finite_affine_full_section_actual (g k : ℕ) (hg : 0<g) (c : ℚ) (hc : c≠0)
    (νQ : ℚ → ℝ) (hνQ : ∀ q,0≤νQ q) :
    ∃ E : ℝ, 0≤E ∧ ∀ (K : Type) [NormedField K] [CharZero K]
      (hK : ∀ q : ℚ, ‖(q:K)‖=νQ q) (hna : IsNonarchimedean (norm : K → ℝ))
      (a b : K) (D A B : K[X]) (y : K → K),
    ‖(c:K)‖≤1 → ‖a‖≤1 → b^2=a^(2*g+1)+(c:K) → D≠0 → B≠0 → IsCoprime A B →
    let f : K[X] := X^(2*g+1)+C (c:K)
    let N := A^2-B^2*f
    N≠0 → D.Splits → N.Splits → 2*D.natDegree+N.natDegree≤2*k →
    (∀ z∈D.roots,y z^2=f.eval z) →
    (D*A).natDegree≤k → (D*B).natDegree≤k-(g+1) →
    (∀ i,‖(D*A).coeff i‖≤1) → (∀ i,‖(D*B).coeff i‖≤1) →
    ((∃ i,(D*A).coeff i=1) ∨ (∃ i,(D*B).coeff i=1)) →
    (D*A).eval a+(D*B).eval a*b≠0 →
    ∃ W : K[X], N∣f-W^2 ∧
      (∀ z : K,N.eval z=0 → B.eval z≠0 ∧ W.eval z=A.eval z/B.eval z) ∧
      let e := 2*k-(2*D.natDegree+N.natDegree)
      let δ := fun t => (fullPencilPoint W y t).elim (graphDistanceToInfinity g a b)
        (fun P => localProjectiveGraphDistance g a b P.1 P.2)
      |Real.log ((cappedFullSupport D N e).map δ).prod-
        Real.log ‖(D*A).eval a+(D*B).eval a*b‖|≤(2*(k:ℝ))*|Real.log ‖(c:K)‖|+E := by
  obtain ⟨E₁,hE₁,hDet⟩ := normed_actual_affine_principal_det_positive_ratio g k (k-(g+1))
    hg c hc νQ hνQ 1 le_rfl
  obtain ⟨E₂,hE₂,hRef⟩ := normed_actual_reference_det_log_bound g k (k-(g+1)) c νQ hνQ
  refine ⟨E₁+E₂,add_nonneg hE₁ hE₂,?_⟩
  intro K _ _ hK hna a b D A B y hcK ha hab hD hB hcop f N hN hDs hNs hcap hy hAdeg hBdeg hA hB' hu hNZ
  have hcC : (c:K)≠0 := by exact_mod_cast hc
  let e := 2*k-(2*D.natDegree+N.natDegree)
  let q : (K[X])[X] := C (C b)+(X-C (C a))*(X^g+C (X:K[X]))
  let r : (K[X])[X] := X^(g+1)+C (X:K[X])
  let ff : (K[X])[X] := X^(2*g+1)+C (C (c:K))
  let Dt := Algebra.norm (K[X]) (AdjoinRoot.mk (q^2-ff) ((D*A).map C+(D*B).map C*q))
  let Dr := Algebra.norm (K[X]) (AdjoinRoot.mk (r^2-ff) ((D*A).map C+(D*B).map C*r))
  have hf : f.map C=ff := by simp [f,ff]
  obtain ⟨V,hV,hrec⟩ := affine_param_reciprocity_with_content g hg (c:K) a b A B D
    hB hcop hDs hN hNs
  change Dt*(paramScalarProduct D (r^2-ff)*paramPrincipalProduct N V r) =
    Dr*(paramScalarProduct D (q^2-ff)*paramPrincipalProduct N V q) at hrec
  obtain ⟨W,hW,hWV,hq,hr⟩ := align_full_pencil_ordinate A B f hcop q r V hN hV
  rw [hq,hr] at hrec
  refine ⟨W,hW,hWV,?_⟩
  have hb := affine_ordinate_is_in_unit_disk hna g (c:K) a b hcK ha hab
  obtain ⟨R,hR,hDt,hRerr⟩ := hDet K hK a b (D*A) (D*B) ha hb
    hAdeg hBdeg hA hB' hu hab hNZ
  obtain ⟨hDr,hDrerr⟩ := hRef K hK (D*A) (D*B) hAdeg hBdeg hA hB' hu
  have hcard : (cappedFullSupport D N e).card=2*k :=
    capped_full_support_card D N k hDs hNs hcap
  have hsep := section_value_ne_zero_excludes_full_tags D N A B W y a b e hN hD hWV hNZ
  have hi := finite_full_section_comparison hna g (c:K) hcK hcC a b D N W y k e
    1 Dt Dr ‖(D*A).eval a+(D*B).eval a*b‖ R
    hab hN hW hy hcard hsep (norm_pos_iff.mpr hNZ) hR (by rw [map_one]; exact zero_lt_one) hDr hDt
  have hrec' : (1:K[X])*Dt*
      (paramScalarProduct D (r^2-f.map C)*paramPrincipalProduct N W r) =
      Dr*((actualArchInfinityFactor g 1 a b)^e*
        (paramScalarProduct D ((fullFinitePencil g a b)^2-f.map C)*
          paramPrincipalProduct N W (fullFinitePencil g a b))) := by
    simp only [actualArchInfinityFactor,fullFinitePencil,if_pos ha,hf,one_pow,one_mul]
    exact hrec
  change |Real.log (unitGaussMeasure hna Dr)|≤E₂ at hDrerr
  have j := hi hrec'
  dsimp only at j
  rw [map_one,Real.log_one,sub_zero] at j
  exact j.trans (by linarith only [hRerr,hDrerr])
end DotFaltIncidence
end

-- FaltFiniteReciprocalFullSectionActual
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
theorem finite_reciprocal_full_section_actual (g k : ℕ) (hg : 0<g) (c : ℚ) (hc : c≠0)
    (νQ : ℚ → ℝ) (hνQ : ∀ q,0≤νQ q) :
    ∃ E : ℝ, 0≤E ∧ ∀ (K : Type) [NormedField K] [CharZero K]
      (hK : ∀ q : ℚ, ‖(q:K)‖=νQ q) (hna : IsNonarchimedean (norm : K → ℝ))
      (a b : K) (D A B : K[X]) (y : K → K),
    ‖(c:K)‖≤1 → g+1≤k → 1<‖a‖ → b^2=a^(2*g+1)+(c:K) → D≠0 → B≠0 → IsCoprime A B →
    let f : K[X] := X^(2*g+1)+C (c:K)
    let N := A^2-B^2*f
    N≠0 → D.Splits → N.Splits → 2*D.natDegree+N.natDegree≤2*k →
    (∀ z∈D.roots,y z^2=f.eval z) →
    (D*A).natDegree≤k → (D*B).natDegree≤k-(g+1) →
    (∀ i,‖(D*A).coeff i‖≤1) → (∀ i,‖(D*B).coeff i‖≤1) →
    ((∃ i,(D*A).coeff i=1) ∨ (∃ i,(D*B).coeff i=1)) →
    (D*A).eval a+(D*B).eval a*b≠0 →
    ∃ W : K[X], N∣f-W^2 ∧
      (∀ z : K,N.eval z=0 → B.eval z≠0 ∧ W.eval z=A.eval z/B.eval z) ∧
      let e := 2*k-(2*D.natDegree+N.natDegree)
      let δ := fun t => (fullPencilPoint W y t).elim (graphDistanceToInfinity g a b)
        (fun P => localProjectiveGraphDistance g a b P.1 P.2)
      |Real.log ((cappedFullSupport D N e).map δ).prod-
        Real.log ‖((D*A).reflect k).eval a⁻¹+
          ((D*B).reflect (k-(g+1))).eval a⁻¹*((a⁻¹)^(g+1)*b)‖-
        Real.log (‖(c:K)‖^k)|≤(2*(k:ℝ))*|Real.log ‖(c:K)‖|+E := by
  obtain ⟨E₁,hE₁,hDet⟩ := normed_actual_reciprocal_principal_det_positive_ratio g k (k-(g+1))
    hg c hc νQ hνQ 1 le_rfl
  obtain ⟨E₂,hE₂,hRef⟩ := normed_actual_reference_det_log_bound g k (k-(g+1)) c νQ hνQ
  refine ⟨E₁+E₂,add_nonneg hE₁ hE₂,?_⟩
  intro K _ _ hK hna a b D A B y hcK hgk ha hab hD hB hcop f N hN hDs hNs hcap hy hAdeg hBdeg hA hB' hu hNZ
  have hcC : (c:K)≠0 := by exact_mod_cast hc
  let e := 2*k-(2*D.natDegree+N.natDegree)
  let u := a⁻¹
  let v := u^(g+1)*b
  have ha₁ : 1<‖a‖ := ha
  have ha₀ : a≠0 := fun h => by rw [h,norm_zero] at ha₁; linarith
  have hu₀ : u≠0 := inv_ne_zero ha₀
  have hU : ‖u‖≤1 := by dsimp [u]; rw [norm_inv]; exact inv_le_one_of_one_le₀ ha₁.le
  have huv : v^2=u+(c:K)*u^(2*g+2) :=
    affine_to_reciprocal_field_curve g (c:K) a b ha₀ hab
  have hvM : ‖v‖≤1 :=
    (reciprocal_reference_ordinate_lt_one hna g u v (c:K)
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
  let α : K[X] := C v-C u*X
  let q : (K[X])[X] := C α*X^(g+1)+C (X:K[X])*X^g
  let r : (K[X])[X] := X^(g+1)+C (X:K[X])
  let ff : (K[X])[X] := X^(2*g+1)+C (C (c:K))
  let w : (K[X])[X] := C (C v)+C (X:K[X])*(X-C (C u))
  let Dt := Algebra.norm (K[X]) (AdjoinRoot.mk
    (C (C ((c:K)⁻¹))*((X+C (C (c:K))*X^(2*g+2))-w^2))
    (((D*A).reflect k).map C+((D*B).reflect (k-(g+1))).map C*w))
  let Dr := Algebra.norm (K[X]) (AdjoinRoot.mk (r^2-ff) ((D*A).map C+(D*B).map C*r))
  let ev := ((D*A).reflect k).eval u+((D*B).reflect (k-(g+1))).eval u*v
  let S : K[X] := C ((-(c:K))^k)
  have hf : f.map C=ff := by simp [f,ff]
  have heval : ev*a^k=(D*A).eval a+(D*B).eval a*b := by
    simpa only [ev,u,v,mul_comm b ((a⁻¹)^(g+1))] using
      even_pole_section_reciprocal_eval g k hgk (D*A) (D*B) hAdeg hBdeg a b ha₀
  have hEv : ev≠0 := fun hz => hNZ (by rw [←heval,hz,zero_mul])
  obtain ⟨V,hV,hrec⟩ := reciprocal_param_reciprocity_with_content g j hg hgj (c:K) u v hcC hu₀
    huv A B D hB hcop hDs hAj hBj hN hNs hNj
  rw [hj,he,reciprocal_full_relation_matches_determinant g (c:K) u v,
    reciprocal_full_section_matches_determinant g k u v (D*A) (D*B)] at hrec
  change S*Dt*(paramScalarProduct D (r^2-ff)*paramPrincipalProduct N V r) =
    Dr*(α^e*(paramScalarProduct D (q^2-ff)*paramPrincipalProduct N V q)) at hrec
  obtain ⟨W,hW,hWV,hq,hr⟩ := align_full_pencil_ordinate A B f hcop q r V hN hV
  rw [hq,hr] at hrec
  refine ⟨W,hW,hWV,?_⟩
  obtain ⟨hAd',hBd',hA',hB'',hu'⟩ := normalized_pair_reflect_bounds k (k-(g+1))
    (D*A) (D*B) hAdeg hBdeg hA hB' hu
  obtain ⟨R,hR,hDt,hRerr⟩ := hDet K hK u v ((D*A).reflect k) ((D*B).reflect (k-(g+1)))
    hU hvM hAd' hBd' hA' hB'' hu' huv hEv
  obtain ⟨hDr,hDrerr⟩ := hRef K hK (D*A) (D*B) hAdeg hBdeg hA hB' hu
  have hS : unitGaussMeasure hna S=‖(c:K)‖^k := by
    rw [gauss_measure_apply]
    change (C ((-(c:K))^k)).gaussNorm (normRingSeminorm K) 1=_
    rw [gaussNorm_C]
    change ‖(-(c:K))^k‖=_
    rw [norm_pow,norm_neg]
  have hspos : 0<unitGaussMeasure hna S := by rw [hS]; exact pow_pos (norm_pos_iff.mpr hcC) _
  have hcard : (cappedFullSupport D N e).card=2*k :=
    capped_full_support_card D N k hDs hNs hcap
  have hsep := section_value_ne_zero_excludes_full_tags D N A B W y a b e hN hD hWV hNZ
  have hi := finite_full_section_comparison hna g (c:K) hcK hcC a b D N W y k e S Dt Dr ‖ev‖ R
    hab hN hW hy hcard hsep (norm_pos_iff.mpr hEv) hR hspos hDr hDt
  have hrec' : S*Dt*
      (paramScalarProduct D (r^2-f.map C)*paramPrincipalProduct N W r) =
      Dr*((actualArchInfinityFactor g 1 a b)^e*
        (paramScalarProduct D ((fullFinitePencil g a b)^2-f.map C)*
          paramPrincipalProduct N W (fullFinitePencil g a b))) := by
    simp only [actualArchInfinityFactor,fullFinitePencil,if_neg (not_le.mpr ha),hf]
    change S*Dt*(paramScalarProduct D (r^2-ff)*paramPrincipalProduct N W r) =
      Dr*(α^e*(paramScalarProduct D (q^2-ff)*paramPrincipalProduct N W q))
    exact hrec
  change |Real.log (unitGaussMeasure hna Dr)|≤E₂ at hDrerr
  have j := hi hrec'
  dsimp only at j
  rw [hS] at j
  exact j.trans (by linarith only [hRerr,hDrerr])
end DotFaltIncidence
end

-- FaltClosedPointIntegerPolynomial
section
open Polynomial
open scoped BigOperators Padic
namespace DotFaltReciprocity
variable (p : ℕ) [Fact (Nat.Prime p)]
noncomputable def closedPointIntegerPolynomial (A : (PadicAlgCl p)[X])
    (h : ∀ i,‖A.coeff i‖≤1) : (ClosedPointIntegers p)[X] :=
  ∑ i ∈ A.support,monomial i
    (⟨A.coeff i,by
      rw [(PadicAlgCl.valued p).v.mem_valuationSubring_iff]
      have hi := h i
      rw [←PadicAlgCl.valuation_coe] at hi
      exact_mod_cast hi⟩ : (ClosedPointIntegers p))
noncomputable def closedPointIntegersEmbedding : (ClosedPointIntegers p) →+* (PadicAlgCl p) :=
  ((PadicAlgCl.valued p).v.valuationSubring).subtype
theorem closed_point_integer_poly_map (A : (PadicAlgCl p)[X]) (h : ∀ i,‖A.coeff i‖≤1) :
    (closedPointIntegerPolynomial p A h).map (closedPointIntegersEmbedding p)=A := by
  classical
  unfold closedPointIntegerPolynomial
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_monomial]
  change (∑ i ∈ A.support,monomial i (A.coeff i))=A
  exact A.sum_monomial_eq
theorem closed_point_int_poly_primitive (A : (PadicAlgCl p)[X]) (h : ∀ i,‖A.coeff i‖≤1)
    (i : ℕ) (hi : A.coeff i=1) :
    (closedPointIntegerPolynomial p A h).map (IsLocalRing.residue (ClosedPointIntegers p))≠0 := by
  let P := closedPointIntegerPolynomial p A h
  let e := closedPointIntegersEmbedding p
  have he : Function.Injective e := Subtype.val_injective
  have hC : P.coeff i=1 := by
    apply he
    rw [←coeff_map,closed_point_integer_poly_map p A h,hi,map_one]
  intro hz
  have hcz := congrArg (fun S : (IsLocalRing.ResidueField (ClosedPointIntegers p))[X] => S.coeff i) hz
  rw [coeff_map,hC,map_one,coeff_zero] at hcz
  exact one_ne_zero hcz
end DotFaltReciprocity
end

-- FaltReferenceDetUnitOverIntegral
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity
variable {R : Type*} [CommRing R] [IsDomain R]
theorem reference_det_unit_of_primitive_residue
    {k E : Type*} [Field k] [Field E] [IsAlgClosed E]
    (red : R →+* k) (emb : k →+* E)
    (ν : AbsoluteValue R ℝ)
    (hbound : ∀ z : R,ν z≤1) (hunit : ∀ z : R,red z≠0 → ν z=1)
    (g : ℕ) (c : R) (A B : R[X])
    (hsec : A.map (emb.comp red)≠0 ∨ B.map (emb.comp red)≠0) :
    let q : (R[X])[X] := X^(g+1)+C (X:R[X])
    let f : (R[X])[X] := X^(2*g+1)+C (C c)
    let D := Algebra.norm (R[X]) (AdjoinRoot.mk (q^2-f) (A.map C+B.map C*q))
    D.gaussNorm ν 1=1 := by
  intro q f D
  have hq : q.Monic := monic_X_pow_add_C _ (by omega)
  have hd : f.natDegree<(q^2).natDegree := by
    dsimp [f,q]
    rw [natDegree_X_pow_add_C,hq.natDegree_pow,natDegree_X_pow_add_C]
    omega
  have hm : (q^2-f).Monic := (leadingCoeff_sub_of_degree_lt (degree_lt_degree hd)).trans (hq.pow 2)
  obtain ⟨t,_,ht⟩ := exists_reference_pencil_det_ne_zero g (emb (red c))
    (A.map (emb.comp red)) (B.map (emb.comp red)) hsec
  apply unit_gauss_of_reduction ν red hbound hunit
  apply determinant_residue_polynomial_ne_zero_of_specialization red emb t _ _ hm
  intro ev
  have heC (x : R) : ev (C x)=emb (red x) := by
    simp [ev]
  have heX : ev (X:R[X])=t := by simp [ev]
  have hecomp : ev.comp Polynomial.C=emb.comp red := by
    ext x
    exact heC x
  have hQ : q.map ev=(X^(g+1)+C t:E[X]) := by simp only [q,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,heX]
  have hF : f.map ev=(X^(2*g+1)+C (emb (red c)):E[X]) := by simp only
    [f,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,heC]
  have hr : (q^2-f).map ev = (X^(g+1)+C t)^2-(X^(2*g+1)+C (emb (red c))) := by
    simp only [Polynomial.map_sub,Polynomial.map_pow,hQ,hF]
  have hs : (A.map C+B.map C*q).map ev=(A.map (emb.comp red)+B.map (emb.comp red)*(X^(g+1)+C t)) := by
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,hecomp,hQ]
  rw [hr,hs]
  exact ht
end DotFaltIncidence
end

-- FaltGaussNormCoefficientMap
section
open Polynomial
namespace DotFaltReciprocity
theorem gauss_map_eq_of_coefficient_norm {R K : Type*} [Semiring R] [NormedField K]
    (f : R →+* K) (ν : AbsoluteValue R ℝ) (hr : ∀ x : R, ν x=‖f x‖)
    (P : R[X]) :
    (P.map f).gaussNorm (normRingSeminorm K) 1=P.gaussNorm ν 1 := by
  let v := normRingSeminorm K
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm v 1 (P.map f)
  obtain ⟨j,hj⟩ := exists_eq_gaussNorm ν 1 P
  have hEq (k : ℕ) : v ((P.map f).coeff k)=ν (P.coeff k) := by
    rw [coeff_map,hr]
    rfl
  simp only [one_pow,mul_one,hEq] at hi
  simp only [one_pow,mul_one] at hj
  apply le_antisymm
  · rw [hi]
    simpa only [one_pow,mul_one] using le_gaussNorm ν P (show (0:ℝ)≤1 by norm_num) i
  · rw [hj,←hEq]
    simpa only [one_pow,mul_one] using le_gaussNorm v (P.map f) (show (0:ℝ)≤1 by norm_num) j
end DotFaltReciprocity
end

-- FaltMappedPencilDetGauss
section
open Polynomial
namespace DotFaltReciprocity
theorem map_monic_test_det_gauss
    {R K : Type*} [CommRing R] [Nontrivial R] [NormedField K]
    (e : R →+* K) (ν : AbsoluteValue R ℝ)
    (he : ∀ x : R,ν x=‖e x‖)
    (f s : (R[X])[X]) (hf : f.Monic) :
    (Algebra.norm (K[X])
      (AdjoinRoot.mk (f.map (Polynomial.mapRingHom e)) (s.map (Polynomial.mapRingHom e)))).gaussNorm
        (normRingSeminorm K) 1 =
      (Algebra.norm (R[X]) (AdjoinRoot.mk f s)).gaussNorm ν 1 := by
  rw [←map_norm_mk_ring (Polynomial.mapRingHom e) f s hf]
  exact gauss_map_eq_of_coefficient_norm e ν he _
end DotFaltReciprocity
end

-- FaltPrimitiveClosedPointFieldReference
section
open Polynomial
open scoped Padic
namespace DotFaltReciprocity
open DotFaltIncidence
variable (p : ℕ) [Fact (Nat.Prime p)]
theorem normalize_closed_point_section_integrally (A B : (PadicAlgCl p)[X]) (h : A≠0 ∨ B≠0) :
    ∃ s : (PadicAlgCl p), s≠0 ∧ ∃ A₀ B₀ : (ClosedPointIntegers p)[X],
      A₀.map (closedPointIntegersEmbedding p)=C s⁻¹*A ∧ B₀.map (closedPointIntegersEmbedding p)=C s⁻¹*B ∧
      (A₀.map (IsLocalRing.residue (ClosedPointIntegers p))≠0 ∨ B₀.map (IsLocalRing.residue (ClosedPointIntegers p))≠0) := by
  obtain ⟨s,hs,hA,hB,hu⟩ := normalize_pair_by_coefficient A B h
  refine ⟨s,hs,closedPointIntegerPolynomial p _ hA,closedPointIntegerPolynomial p _ hB,
    closed_point_integer_poly_map p _ hA,closed_point_integer_poly_map p _ hB,?_⟩
  rcases hu with ⟨i,hi⟩ | ⟨i,hi⟩
  · exact Or.inl (closed_point_int_poly_primitive p _ hA i hi)
  · exact Or.inr (closed_point_int_poly_primitive p _ hB i hi)
theorem closed_point_reference_norm_unit_in_field (g : ℕ) (c : (ClosedPointIntegers p)) (A B : (ClosedPointIntegers p)[X])
    (hsec : A.map (IsLocalRing.residue (ClosedPointIntegers p))≠0 ∨ B.map (IsLocalRing.residue (ClosedPointIntegers p))≠0) :
    let q : ((PadicAlgCl p)[X])[X] := X^(g+1)+C (X:(PadicAlgCl p)[X])
    let f : ((PadicAlgCl p)[X])[X] := X^(2*g+1)+C (C ((closedPointIntegersEmbedding p) c))
    (Algebra.norm ((PadicAlgCl p)[X]) (AdjoinRoot.mk (q^2-f) ((A.map (closedPointIntegersEmbedding p)).map C+(B.map (closedPointIntegersEmbedding p)).map C*q))).gaussNorm
      (normRingSeminorm (PadicAlgCl p)) 1=1 := by
  intro q f
  let k := IsLocalRing.ResidueField (ClosedPointIntegers p)
  let E := AlgebraicClosure k
  let e : k →+* E := algebraMap k E
  have hsec' : A.map (e.comp (IsLocalRing.residue (ClosedPointIntegers p)))≠0 ∨ B.map (e.comp (IsLocalRing.residue (ClosedPointIntegers p)))≠0 := by
    rw [←Polynomial.map_map,←Polynomial.map_map]
    exact hsec.imp (fun h => fun hz => h (Polynomial.map_injective e e.injective (hz.trans (Polynomial.map_zero e).symm)))
      (fun h => fun hz => h (Polynomial.map_injective e e.injective (hz.trans (Polynomial.map_zero e).symm)))
  let q₀ : ((ClosedPointIntegers p)[X])[X] := X^(g+1)+C (X:(ClosedPointIntegers p)[X])
  let f₀ : ((ClosedPointIntegers p)[X])[X] := X^(2*g+1)+C (C c)
  have hm : q₀.Monic := monic_X_pow_add_C _ (by omega)
  have hd : f₀.natDegree<(q₀^2).natDegree := by
    dsimp [q₀,f₀]
    rw [natDegree_X_pow_add_C,hm.natDegree_pow,natDegree_X_pow_add_C]
    omega
  have hM : (q₀^2-f₀).Monic := (leadingCoeff_sub_of_degree_lt (degree_lt_degree hd)).trans (hm.pow 2)
  have h := map_monic_test_det_gauss (closedPointIntegersEmbedding p) (closedPointAbsoluteValue p) (fun x => rfl)
    (q₀^2-f₀) (A.map C+B.map C*q₀) hM
  rw [reference_det_unit_of_primitive_residue (IsLocalRing.residue (ClosedPointIntegers p)) e (closedPointAbsoluteValue p)
    (closedPointAbsoluteValue_le_one p) (closedPointAbsoluteValue_eq_one_of_residue_ne p) g c A B hsec'] at h
  have hcomp : (Polynomial.mapRingHom (closedPointIntegersEmbedding p)).comp C = C.comp (closedPointIntegersEmbedding p) := by
    ext z : 1
    change (C z).map (closedPointIntegersEmbedding p)=C ((closedPointIntegersEmbedding p) z)
    exact Polynomial.map_C _
  have hX : (Polynomial.mapRingHom (closedPointIntegersEmbedding p)) (X:(ClosedPointIntegers p)[X])=(X:(PadicAlgCl p)[X]) := Polynomial.map_X _
  have hqmap : q₀.map (Polynomial.mapRingHom (closedPointIntegersEmbedding p))=q := by
    simp only [q₀,q,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,hX]
  have hfmap : f₀.map (Polynomial.mapRingHom (closedPointIntegersEmbedding p))=f := by
    simp only [f₀,f,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
    change _ + C ((C c).map (closedPointIntegersEmbedding p)) = _
    rw [Polynomial.map_C]
  have hrmap : (q₀^2-f₀).map (Polynomial.mapRingHom (closedPointIntegersEmbedding p))=q^2-f := by
    simp only [Polynomial.map_sub,Polynomial.map_pow,hqmap,hfmap]
  have hsmap : (A.map C+B.map C*q₀).map (Polynomial.mapRingHom (closedPointIntegersEmbedding p)) =
      (A.map (closedPointIntegersEmbedding p)).map C+(B.map (closedPointIntegersEmbedding p)).map C*q := by
    simp only [Polynomial.map_add,Polynomial.map_mul,hqmap,Polynomial.map_map,hcomp]
  rw [hrmap,hsmap] at h
  exact h
end DotFaltReciprocity
end

-- FaltActualAffineDetGoodAmbient
section
open Polynomial
open scoped Padic
namespace DotFaltReciprocity
open DotFaltIncidence
variable (p : ℕ) [Fact (Nat.Prime p)]
theorem closed_point_affine_norm_exact_in_field
    (g : ℕ) (hg : 0<g) (x y c : (ClosedPointIntegers p)) (A B : (ClosedPointIntegers p)[X])
    (hc : y^2=(X^(2*g+1)+C c : (ClosedPointIntegers p)[X]).eval x)
    (hC : (closedPointAbsoluteValue p) c=1) (h₂ : (closedPointAbsoluteValue p) (2:(ClosedPointIntegers p))=1) (hd : (closedPointAbsoluteValue p) ((2*g+1:ℕ):(ClosedPointIntegers p))=1)
    (hsec : A.map (IsLocalRing.residue (ClosedPointIntegers p))≠0 ∨ B.map (IsLocalRing.residue (ClosedPointIntegers p))≠0) :
    let q : ((PadicAlgCl p)[X])[X] := C (C ((closedPointIntegersEmbedding p) y))+(X-C (C ((closedPointIntegersEmbedding p) x)))*(X^g+C (X:(PadicAlgCl p)[X]))
    let f : ((PadicAlgCl p)[X])[X] := X^(2*g+1)+C (C ((closedPointIntegersEmbedding p) c))
    (Algebra.norm ((PadicAlgCl p)[X]) (AdjoinRoot.mk (q^2-f) ((A.map (closedPointIntegersEmbedding p)).map C+(B.map (closedPointIntegersEmbedding p)).map C*q))).gaussNorm
      (normRingSeminorm (PadicAlgCl p)) 1=‖(closedPointIntegersEmbedding p) (A.eval x+B.eval x*y)‖ := by
  intro q f
  let k := IsLocalRing.ResidueField (ClosedPointIntegers p)
  let E := AlgebraicClosure k
  let e : k →+* E := algebraMap k E
  have hsec' : A.map (e.comp (IsLocalRing.residue (ClosedPointIntegers p)))≠0 ∨ B.map (e.comp (IsLocalRing.residue (ClosedPointIntegers p)))≠0 := by
    rw [←Polynomial.map_map,←Polynomial.map_map]
    exact hsec.imp (fun h => fun hz => h (Polynomial.map_injective e e.injective (hz.trans (Polynomial.map_zero e).symm)))
      (fun h => fun hz => h (Polynomial.map_injective e e.injective (hz.trans (Polynomial.map_zero e).symm)))
  let q₀ : ((ClosedPointIntegers p)[X])[X] := C (C y)+(X-C (C x))*(X^g+C (X:(ClosedPointIntegers p)[X]))
  let f₀ : ((ClosedPointIntegers p)[X])[X] := X^(2*g+1)+C (C c)
  obtain ⟨r,hr,hm⟩ := high_pencil_residual_ring g hg (C x) (C y) (X:(ClosedPointIntegers p)[X]) (C c)
    (by simpa only [eval_add,eval_pow,eval_X,eval_C,map_pow,map_add] using congrArg (C : (ClosedPointIntegers p) →+* (ClosedPointIntegers p)[X]) hc)
  have hM : (q₀^2-f₀).Monic := by
    change q₀^2-f₀=(X-C (C x))*r at hr
    rw [hr]
    exact (monic_X_sub_C _).mul hm
  have h := map_monic_test_det_gauss (closedPointIntegersEmbedding p) (closedPointAbsoluteValue p) (fun x => rfl)
    (q₀^2-f₀) (A.map C+B.map C*q₀) hM
  have hu := closed_point_affine_principal_gauss p g hg x y c A B hc hC h₂ hd hsec'
  rw [hu] at h
  have hcomp : (Polynomial.mapRingHom (closedPointIntegersEmbedding p)).comp C = C.comp (closedPointIntegersEmbedding p) := by
    ext z : 1
    change (C z).map (closedPointIntegersEmbedding p)=C ((closedPointIntegersEmbedding p) z)
    exact Polynomial.map_C _
  have hX : (Polynomial.mapRingHom (closedPointIntegersEmbedding p)) (X:(ClosedPointIntegers p)[X])=(X:(PadicAlgCl p)[X]) := Polynomial.map_X _
  have hC₀ (z : (ClosedPointIntegers p)) : (Polynomial.mapRingHom (closedPointIntegersEmbedding p)) (C z)=C ((closedPointIntegersEmbedding p) z) := Polynomial.map_C _
  have hqmap : q₀.map (Polynomial.mapRingHom (closedPointIntegersEmbedding p))=q := by
    simp only [q₀,q,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C,hX,hC₀]
  have hfmap : f₀.map (Polynomial.mapRingHom (closedPointIntegersEmbedding p))=f := by
    simp only [f₀,f,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,hC₀]
  have hrmap : (q₀^2-f₀).map (Polynomial.mapRingHom (closedPointIntegersEmbedding p))=q^2-f := by
    simp only [Polynomial.map_sub,Polynomial.map_pow,hqmap,hfmap]
  have hsmap : (A.map C+B.map C*q₀).map (Polynomial.mapRingHom (closedPointIntegersEmbedding p)) =
      (A.map (closedPointIntegersEmbedding p)).map C+(B.map (closedPointIntegersEmbedding p)).map C*q := by
    simp only [Polynomial.map_add,Polynomial.map_mul,hqmap,Polynomial.map_map,hcomp]
  rw [hrmap,hsmap] at h
  exact h
end DotFaltReciprocity
end

-- FaltActualReciprocalDetGoodAmbient
section
open Polynomial
open scoped Padic
namespace DotFaltReciprocity
open DotFaltIncidence
variable (p : ℕ) [Fact (Nat.Prime p)]
theorem closed_point_reciprocal_norm_exact_in_field
    (g : ℕ) (hg : 0<g) (x y c cI : (ClosedPointIntegers p)) (hI : cI*c=1) (A B : (ClosedPointIntegers p)[X])
    (hc : y^2=(X+C c*X^(2*g+2) : (ClosedPointIntegers p)[X]).eval x)
    (h₂ : (closedPointAbsoluteValue p) (2:(ClosedPointIntegers p))=1) (hd : (closedPointAbsoluteValue p) ((2*g+1:ℕ):(ClosedPointIntegers p))=1)
    (hsec : A.map (IsLocalRing.residue (ClosedPointIntegers p))≠0 ∨ B.map (IsLocalRing.residue (ClosedPointIntegers p))≠0) :
    let q : ((PadicAlgCl p)[X])[X] := C (C ((closedPointIntegersEmbedding p) y))+C (X:(PadicAlgCl p)[X])*(X-C (C ((closedPointIntegersEmbedding p) x)))
    let f : ((PadicAlgCl p)[X])[X] := X+C (C ((closedPointIntegersEmbedding p) c))*X^(2*g+2)
    (Algebra.norm ((PadicAlgCl p)[X]) (AdjoinRoot.mk (C (C ((closedPointIntegersEmbedding p) cI))*(f-q^2)) ((A.map (closedPointIntegersEmbedding p)).map C+(B.map (closedPointIntegersEmbedding p)).map C*q))).gaussNorm
      (normRingSeminorm (PadicAlgCl p)) 1=‖(closedPointIntegersEmbedding p) (A.eval x+B.eval x*y)‖ := by
  intro q f
  let k := IsLocalRing.ResidueField (ClosedPointIntegers p)
  let E := AlgebraicClosure k
  let e : k →+* E := algebraMap k E
  have hsec' : A.map (e.comp (IsLocalRing.residue (ClosedPointIntegers p)))≠0 ∨ B.map (e.comp (IsLocalRing.residue (ClosedPointIntegers p)))≠0 := by
    rw [←Polynomial.map_map,←Polynomial.map_map]
    exact hsec.imp (fun h => fun hz => h (Polynomial.map_injective e e.injective (hz.trans (Polynomial.map_zero e).symm)))
      (fun h => fun hz => h (Polynomial.map_injective e e.injective (hz.trans (Polynomial.map_zero e).symm)))
  let q₀ : ((ClosedPointIntegers p)[X])[X] := C (C y)+C (X:(ClosedPointIntegers p)[X])*(X-C (C x))
  let f₀ : ((ClosedPointIntegers p)[X])[X] := X+C (C c)*X^(2*g+2)
  obtain ⟨r,hr,hm⟩ := reciprocal_pencil_residual_ring (2*g+2) (by omega)
    (C x) (C y) (X:(ClosedPointIntegers p)[X]) (C c) (C cI) (by rw [←C_mul,hI,C_1])
    (by simpa only [eval_add,eval_pow,eval_X,eval_C,eval_mul,map_pow,map_add,map_mul] using congrArg (C : (ClosedPointIntegers p) →+* (ClosedPointIntegers p)[X]) hc)
  have hM : (C (C cI)*(f₀-q₀^2)).Monic := by
    change C (C cI)*(f₀-q₀^2)=(X-C (C x))*r at hr
    rw [hr]
    exact (monic_X_sub_C _).mul hm
  have h := map_monic_test_det_gauss (closedPointIntegersEmbedding p) (closedPointAbsoluteValue p) (fun x => rfl)
    (C (C cI)*(f₀-q₀^2)) (A.map C+B.map C*q₀) hM
  have hu := closed_point_reciprocal_principal_gauss p g hg x y c cI hI A B hc h₂ hd hsec'
  rw [hu] at h
  have hcomp : (Polynomial.mapRingHom (closedPointIntegersEmbedding p)).comp C = C.comp (closedPointIntegersEmbedding p) := by
    ext z : 1
    change (C z).map (closedPointIntegersEmbedding p)=C ((closedPointIntegersEmbedding p) z)
    exact Polynomial.map_C _
  have hX : (Polynomial.mapRingHom (closedPointIntegersEmbedding p)) (X:(ClosedPointIntegers p)[X])=(X:(PadicAlgCl p)[X]) := Polynomial.map_X _
  have hC₀ (z : (ClosedPointIntegers p)) : (Polynomial.mapRingHom (closedPointIntegersEmbedding p)) (C z)=C ((closedPointIntegersEmbedding p) z) := Polynomial.map_C _
  have hqmap : q₀.map (Polynomial.mapRingHom (closedPointIntegersEmbedding p))=q := by
    simp only [q₀,q,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C,hX,hC₀]
  have hfmap : f₀.map (Polynomial.mapRingHom (closedPointIntegersEmbedding p))=f := by
    simp only [f₀,f,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,hC₀]
  have hrmap : (C (C cI)*(f₀-q₀^2)).map (Polynomial.mapRingHom (closedPointIntegersEmbedding p))=C (C ((closedPointIntegersEmbedding p) cI))*(f-q^2) := by
    simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,hqmap,hfmap,hC₀]
  have hsmap : (A.map C+B.map C*q₀).map (Polynomial.mapRingHom (closedPointIntegersEmbedding p)) =
      (A.map (closedPointIntegersEmbedding p)).map C+(B.map (closedPointIntegersEmbedding p)).map C*q := by
    simp only [Polynomial.map_add,Polynomial.map_mul,hqmap,Polynomial.map_map,hcomp]
  rw [hrmap,hsmap] at h
  exact h
end DotFaltReciprocity
end
