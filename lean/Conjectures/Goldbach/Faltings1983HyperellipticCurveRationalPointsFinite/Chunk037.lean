import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk036

-- FaltActualPrincipalGlobalGraphDefect
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped Padic BigOperators
namespace DotFaltMumford
open DotFaltGraphHomogenize DotFaltReciprocity DotFaltIncidence
variable (g k : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g (c:ℚ)) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) (c:ℚ)
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualClosedPrimeDegree (P : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})) : ℝ := Module.finrank ℚ ((CurveAffineIntegers g (c:ℚ)) ⧸ P.val)
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_bounded_cap_principal_graph_defect (hg : 0<g) (hk : g+1≤k) :
    ∃ C : ℝ,0≤C ∧
      ∀ (w₁ w₀ : CappedRationalSection g k (c:ℚ)) (T : Finset ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})) (coef : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P}) → ℝ) (n : ℝ),
        (∀ q∈T,w₁.elt∉q.val) → (∀ q∈T,w₀.elt∉q.val) →
        (∑ q∈T,coef q*actualClosedPrimeDegree g c q)=0 → 0≤n →
        (∑ q∈T,|coef q| * actualClosedPrimeDegree g c q)≤n →
        |∑ q∈T,coef q*signedActualAdelicOrbitLog w₁ w₀ q.val|≤n*C := by
  classical
  let bad := actualCurveBadPrimes g c
  obtain ⟨E,hE,hArch⟩ := actual_signed_orbit_arch g k (c:ℚ) hg hk
  let loss : ℕ → ℝ := fun p => if hp : Nat.Prime p then
      letI : Fact (Nat.Prime p) := ⟨hp⟩
      (actual_signed_orbit_finite_uniform g k c hg hk p).choose
    else 0
  have hLoss (p : ℕ) : 0≤loss p := by
    by_cases hp : Nat.Prime p
    · letI : Fact (Nat.Prime p) := ⟨hp⟩
      simpa only [loss,dif_pos hp] using (actual_signed_orbit_finite_uniform g k c hg hk p).choose_spec.1
    · simp [loss,hp]
  refine ⟨E+∑ p∈bad,loss p,add_nonneg hE (Finset.sum_nonneg (fun p _ => hLoss p)),?_⟩
  intro w₁ w₀ T coef n h₁ h₀ hdeg hn hbudget
  let d := actualClosedPrimeDegree g c
  let Norm : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P}) → ℚ := fun q => actualInverseOrbitNorm w₁ w₀ q.val q.property
  let Fin : ℕ → ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P}) → ℝ := fun p q => signedActualFiniteOrbitLog w₁ w₀ p q.val
  let Arch : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P}) → ℝ := fun q => signedActualOrbitLog (K:=ℂ) w₁ w₀ q.val
  have hnZ (q : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})) (hq : q∈T) : Norm q≠0 :=
    actual_inverse_orbit_norm_nonzero w₁ w₀ q.val q.property (h₁ q hq) (h₀ q hq)
  have hSup (q : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})) (hq : q∈T) : ∃ S : Finset ℕ, Function.support (fun p => Fin p q) ⊆ ↑S :=
    signed_actual_finite_support w₁ w₀ q.val q.property (h₁ q hq) (h₀ q hq)
  let U (q : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})) : Finset ℕ := if hq : q∈T then (hSup q hq).choose else ∅
  let W (q : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})) : Finset ℕ :=
    U q ∪ (Norm q).num.natAbs.factorization.support ∪ (Norm q).den.factorization.support
  let S := (T.biUnion W).filter Nat.Prime
  have hPrimeOfSupp (A p : ℕ) (hp : p∈A.factorization.support) : p.Prime := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hp) (Nat.factorization_eq_zero_of_not_prime _ hn)
  have hNS (q : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})) (hq : q∈T) : (Norm q).num.natAbs.factorization.support⊆S := by
    intro p hp
    have hu : p∈W q := Finset.mem_union_left _ (Finset.mem_union_right _ hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨q,hq,hu⟩,hPrimeOfSupp _ p hp⟩
  have hDS (q : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})) (hq : q∈T) : (Norm q).den.factorization.support⊆S := by
    intro p hp
    have hu : p∈W q := Finset.mem_union_right _ hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨q,hq,hu⟩,hPrimeOfSupp _ p hp⟩
  have hGS (q : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})) (hq : q∈T) : Function.support (fun p => Fin p q)⊆↑S := by
    intro p hp
    have hpU : p∈U q := by simpa only [U,dif_pos hq] using (Finset.mem_coe.mp ((hSup q hq).choose_spec hp))
    have hpW : p∈W q := Finset.mem_union_left _ (Finset.mem_union_left _ hpU)
    have hpP : p.Prime := by
      by_contra hh
      exact hp (by simp only [Fin,signedActualFiniteOrbitLog,dif_neg hh])
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨q,hq,hpW⟩,hpP⟩
  obtain ⟨Ωa,hΩa⟩ := hArch w₁ w₀
  have hAA : ∀ q∈T, |Arch q-Real.log |(Norm q:ℝ)|-d q*Ωa|≤d q*E :=
    fun q hq => hΩa q.val q.property (h₁ q hq) (h₀ q hq)
  have hLoc (p : ℕ) (hp : p∈S) : ∃ Ω : ℝ,∀ q∈T,
      |Fin p q-ratFiniteLog (Norm q) p-d q*Ω|≤d q*(if p∈bad then loss p else 0) := by
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    letI : Fact (Nat.Prime p) := ⟨hp'⟩
    by_cases hb : p∈bad
    · obtain ⟨Ω,hΩ⟩ := (actual_signed_orbit_finite_uniform g k c hg hk p).choose_spec.2 w₁ w₀
      refine ⟨Ω,fun q hq => ?_⟩
      rw [if_pos hb,show loss p=(actual_signed_orbit_finite_uniform g k c hg hk p).choose
        by simp only [loss,dif_pos hp']]
      change |signedActualFiniteOrbitLog w₁ w₀ p q.val-ratFiniteLog (Norm q) p-d q*Ω|≤_
      rw [signedActualFiniteOrbitLog_at_prime]
      exact hΩ q.val q.property (h₁ q hq) (h₀ q hq)
    · obtain ⟨Ω,hΩ⟩ := actual_signed_orbit_finite_good g k c hg hk p hb w₁ w₀
      refine ⟨Ω,fun q hq => ?_⟩
      rw [if_neg hb,mul_zero]
      change |signedActualFiniteOrbitLog w₁ w₀ p q.val-ratFiniteLog (Norm q) p-d q*Ω|≤0
      rw [signedActualFiniteOrbitLog_at_prime]
      exact hΩ q.val q.property (h₁ q hq) (h₀ q hq)
  let scale (p : ℕ) := if hp : p∈S then (hLoc p hp).choose else 0
  have hF : ∀ p∈S,∀ q∈T,|Fin p q-ratFiniteLog (Norm q) p-d q*scale p|≤
    d q*(if p∈bad then loss p else 0) := by
      intro p hp q hq
      simpa only [scale,dif_pos hp] using (hLoc p hp).choose_spec q hq
  have h := global_weighted_defect_with_fixed_bad_loss S bad T coef d n Norm
    hNS hDS hnZ hdeg hbudget Arch Fin Ωa E scale loss hn hE (fun p _ => hLoss p) hAA hF
  have htotal : (∑ q∈T,coef q*signedActualAdelicOrbitLog w₁ w₀ q.val) =
    ∑ q∈T,coef q*(Arch q+∑ p∈S,Fin p q) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact congrArg (fun z => coef q*z) (signed_actual_adelic_orbit_sum_eq_of_support
        w₁ w₀ q.val S (hGS q hq))
  rw [htotal]
  exact h
end DotFaltMumford
end

-- FaltActualSectionHeightAnchor
section
open UniqueFactorizationMonoid
open scoped BigOperators
namespace DotFaltMumford
variable (g k : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1500000 in
theorem actual_section_signed_height_bounded_by_anchor (hg : 0<g) (hk : g+1≤k)
    (w₁ w₀ : CappedRationalSection g k (c:ℚ)) (q : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P}))
    (hq₁ : w₁.elt∉q.val) (hq₀ : w₀.elt∉q.val)
    (hq : 0<actualClosedPrimeDegree g c q) :
    ∃ C : ℝ,0≤C ∧ ∀ p : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P}),w₁.elt∉p.val → w₀.elt∉p.val →
      0≤actualClosedPrimeDegree g c p →
      |signedActualAdelicOrbitLog w₁ w₀ p.val|≤actualClosedPrimeDegree g c p*C := by
  classical
  obtain ⟨C,hC,hBound⟩ := actual_bounded_cap_principal_graph_defect g k c hg hk
  let f : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P}) → ℝ := fun p => signedActualAdelicOrbitLog w₁ w₀ p.val
  let d := actualClosedPrimeDegree g c
  let a := |f q|/d q
  have ha : 0≤a := div_nonneg (abs_nonneg _) hq.le
  refine ⟨2*C+a,by positivity,?_⟩
  intro p hp₁ hp₀ hp
  change |f p|≤d p*(2*C+a)
  by_cases he : p=q
  · subst p
    have hl : d q*a=|f q| := by dsimp only [a]; rw [mul_comm,div_mul_cancel₀ _ (show d q≠0 from hq.ne')]
    nlinarith only [hl,mul_nonneg hq.le hC]
  · let coeff : ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})→ℝ := fun x => if x=p then 1 else -(d p / d q)
    have hcp : coeff p=1 := by unfold coeff; rw [if_pos rfl]
    have hcq : coeff q= -(d p/d q) := by unfold coeff; rw [if_neg (Ne.symm he)]
    have h₁ : ∀ x∈({p,q}:Finset ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})),w₁.elt∉x.val := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hp₁
      · rw [Finset.mem_singleton.mp hx]; exact hq₁
    have h₀ : ∀ x∈({p,q}:Finset ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})),w₀.elt∉x.val := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hp₀
      · rw [Finset.mem_singleton.mp hx]; exact hq₀
    have hdp : -(d p/d q)*d q= -d p := by
      rw [neg_mul,div_mul_cancel₀ _ hq.ne']
    have htotal : ∑ x∈({p,q}:Finset ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})),coeff x*d x=0 := by
      simp only [Finset.sum_pair he,hcp,hcq,one_mul,hdp,add_neg_cancel]
    have hbudget : ∑ x∈({p,q}:Finset ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})),|coeff x| *d x≤2*d p := by
      simp only [Finset.sum_pair he,hcp,hcq,abs_one,one_mul,
        abs_neg,two_mul]
      have hh : 0≤d p/d q := div_nonneg hp hq.le
      rw [abs_of_nonneg hh,div_mul_cancel₀ _ (show d q≠0 from hq.ne')]
    have h := hBound w₁ w₀ {p,q} coeff (2*d p) h₁ h₀ htotal (by positivity) hbudget
    change |∑ x∈({p,q}:Finset ({P : Ideal (CurveAffineIntegers g (c:ℚ)) // Prime P})),coeff x*f x|≤2*d p*C at h
    simp only [Finset.sum_pair he,hcp,hcq,one_mul,neg_mul,←sub_eq_add_neg] at h
    have hterm : |(d p/d q)*f q|=d p*a := by
      rw [abs_mul,abs_of_nonneg (div_nonneg hp hq.le)]
      dsimp only [a]
      ring
    calc
      |f p| = |(f p-(d p/d q)*f q)+(d p/d q)*f q| := by rw [sub_add_cancel]
      _ ≤ |f p-(d p/d q)*f q|+|(d p/d q)*f q| := abs_add_le _ _
      _ ≤ 2*d p*C+d p*a := add_le_add h hterm.le
      _ = _ := by ring
end DotFaltMumford
end

-- FaltCappedRationalSectionFromPole
section
open Polynomial
namespace DotFaltMumford
open DotFaltReciprocity DotFaltIncidence DotFaltAffineIntegral
variable (g k : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
theorem capped_rational_section_exists_from_pole_bound (A B : ℚ[X])
    (hB : B≠0) (hcap : sectionPoleWeight g A B≤2*k) :
    ∃ w : CappedRationalSection g k c, w.rawA=A ∧ w.rawB=B ∧
      w.pad=2*k-sectionPoleWeight g A B := by
  obtain ⟨D,A₀,B₀,hD,hB₀,hcop,hAeq,hBeq,_,_,_,_⟩ :=
    primitive_content_even_cap g k c A B hB hcap
  obtain ⟨hAdeg,hBdeg,hNdeg⟩ := section_polynomials_bounded_by_even_cap g k c A B hcap
  have hN : A₀^2-B₀^2*(((X:ℚ[X])^(2*g+1)+C c))≠0 := affine_section_norm_ne_zero g c A₀ B₀ (Or.inr hB₀)
  have hfac : A^2-B^2*(((X:ℚ[X])^(2*g+1)+C c))=D^2*(A₀^2-B₀^2*(((X:ℚ[X])^(2*g+1)+C c))) := by rw [hAeq,hBeq]; ring
  have hd : (A^2-B^2*(((X:ℚ[X])^(2*g+1)+C c))).natDegree=2*D.natDegree+(A₀^2-B₀^2*(((X:ℚ[X])^(2*g+1)+C c))).natDegree := by
    rw [hfac,natDegree_mul (pow_ne_zero 2 hD) hN,natDegree_pow]
  let w : CappedRationalSection g k c :=
    ⟨D,A₀,B₀,hD,hB₀,hcop,hN,hd ▸ hNdeg,hAeq ▸ hAdeg,hBeq ▸ hBdeg⟩
  refine ⟨w,hAeq.symm,hBeq.symm,?_⟩
  change 2*k-(2*D.natDegree+(A₀^2-B₀^2*(((X:ℚ[X])^(2*g+1)+C c))).natDegree)=_
  rw [←hd,norm_degree_eq_section_pole]
theorem capped_rational_section_exists_from_norm_bound (z : (CurveAffineIntegers g c))
    (hcap : (actualSectionNorm g c (Fact.out : c≠0) z).natDegree≤2*k)
    (hB : ((quadraticAffineIntegralEquiv g c (Fact.out : c≠0)).symm z).im≠0) :
    ∃ w : CappedRationalSection g k c,w.elt=z ∧
      w.pad=2*k-(actualSectionNorm g c (Fact.out : c≠0) z).natDegree := by
  let E := quadraticAffineIntegralEquiv g c (Fact.out : c≠0)
  let A := (E.symm z).re
  let B := (E.symm z).im
  have hZ : algebraMap ℚ[X] (CurveAffineIntegers g c) A+algebraMap ℚ[X] (CurveAffineIntegers g c) B*yA (2*g+1) c=z :=
    (quadraticAffineIntegralEquiv_pair g c (Fact.out : c≠0) A B).symm.trans (E.apply_symm_apply z)
  have hw := actual_section_weight_eq_norm_degree g c (Fact.out : c≠0) A B
  dsimp only at hw
  rw [hZ] at hw
  obtain ⟨w,hA,hB',hpad⟩ := capped_rational_section_exists_from_pole_bound g k c A B hB (hw ▸ hcap)
  refine ⟨w,?_,hpad.trans (congrArg (fun z : ℕ => 2*k-z) hw.symm)⟩
  rw [CappedRationalSection.elt,hA,hB',hZ]
end DotFaltMumford
end

-- FaltCappedSectionAffineDegree
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltReciprocity DotFaltInvolution DotFaltIncidence
variable {g k : ℕ} [Fact (Odd (2*g+1))] {c : ℚ} [Fact (c≠0)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem capped_section_affine_degree_eq (w : CappedRationalSection g k c) :
    ((normalizedFactors w.ideal).map (fun P => Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ P))).sum =
    2*w.D.natDegree+(w.A^2-w.B^2*(((X:ℚ[X])^(2*g+1)+C c))).natDegree := by
  let j := Rat.castHom ℂ
  let f : ℂ[X] := X^(2*g+1)+C (c:ℂ)
  let N : ℂ[X] := (w.A.map j)^2-(w.B.map j)^2*f
  have hn : (w.A^2-w.B^2*(((X:ℚ[X])^(2*g+1)+C c))).map j=N := by
    simp only [N,f,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,show j c=(c:ℂ) from rfl]
  have hN : N≠0 := hn ▸ map_ne_zero w.hnN
  have hD : w.D.map j≠0 := map_ne_zero w.hnD
  have hr (z : ℂ) : ∃ y : ℂ,y^2=f.eval z := IsAlgClosed.exists_pow_nat_eq _ (by decide)
  let y := fun z => (hr z).choose
  have hy : ∀ z∈(w.D.map j).roots,(y z)^2=f.eval z := fun z _ => (hr z).choose_spec
  obtain ⟨W,M,_,hm,hpack⟩ := actual_section_affine_orbit_packing g c w.D w.A w.B y
    hD (w.cop.map (Polynomial.mapRingHom j)) hN hy
    (rational_full_section_ideal_ne_bot g c w.D w.A w.B w.hnD w.hnB)
  have hp (P : Ideal (CurveAffineIntegers g c)) (hp : P∈normalizedFactors w.ideal) :
      (M P).card=Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ P) := by
    have hPr : Prime P := prime_of_normalized_factor _ hp
    let C := actualOrbitChart g c P hPr
    have hIso : M P=actualClosedOrbitPoints (K:=ℂ) g c P :=
      actualClosedOrbitPoints_matches g c hPr _ (hm P hp).1 (hm P hp).2.1 (hm P hp).2.2
    rw [hIso,actualClosedOrbitPoints_prime g c P hPr,chartRootPoints,Multiset.card_map]
    exact ((IsAlgClosed.splits (C.r.map j)).natDegree_eq_card_roots.symm.trans
      (natDegree_map_eq_of_injective j.injective C.r)).trans C.deg_eq
  have hCard : ((normalizedFactors w.ideal).bind M).card =
      ((normalizedFactors w.ideal).map (fun P => Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ P))).sum := by
    rw [Multiset.card_bind]
    congr 1
    exact Multiset.map_congr rfl hp
  have hh := congrArg Multiset.card hpack
  change ((N.roots.map (fun z => (z,-W.eval z)))+
    ((w.D.map j).roots.map (fun z => (z,y z)))+
    ((w.D.map j).roots.map (fun z => (z,-y z)))).card =
    ((normalizedFactors w.ideal).bind M).card at hh
  rw [hCard,Multiset.card_add,Multiset.card_add,Multiset.card_map,Multiset.card_map,Multiset.card_map,
    ←(IsAlgClosed.splits N).natDegree_eq_card_roots,
    ←(IsAlgClosed.splits (w.D.map j)).natDegree_eq_card_roots,←hn,
    natDegree_map_eq_of_injective j.injective,natDegree_map_eq_of_injective j.injective] at hh
  exact hh.symm.trans (by omega)
end DotFaltMumford
end

-- FaltActualAffineIdealDegree
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltIncidence
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 200000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def actualAffineIdealDegree (I : Ideal (CurveAffineIntegers g c)) : ℕ :=
  ((normalizedFactors I).map (fun P => Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ P))).sum
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem actual_affine_ideal_degree_mul (I J : Ideal (CurveAffineIntegers g c)) (hI : I≠⊥) (hJ : J≠⊥) :
    actualAffineIdealDegree g c (I*J)=actualAffineIdealDegree g c I+actualAffineIdealDegree g c J := by
  unfold actualAffineIdealDegree
  rw [normalizedFactors_mul hI hJ,Multiset.map_add,Multiset.sum_add]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem capped_section_affine_degree_norm (k : ℕ) (w : CappedRationalSection g k c) :
    actualAffineIdealDegree g c w.ideal=(actualSectionNorm g c (Fact.out : c≠0) w.elt).natDegree := by
  rw [actualAffineIdealDegree,capped_section_affine_degree_eq]
  have hn := actual_section_weight_eq_norm_degree g c (Fact.out : c≠0) w.rawA w.rawB
  change (actualSectionNorm g c (Fact.out : c≠0) w.elt).natDegree=_ at hn
  rw [hn,←norm_degree_eq_section_pole]
  unfold CappedRationalSection.rawA CappedRationalSection.rawB
  have h : (w.D*w.A)^2-(w.D*w.B)^2*(X^(2*g+1)+C c)=w.D^2*(w.A^2-w.B^2*(X^(2*g+1)+C c)) := by ring
  rw [h,natDegree_mul (pow_ne_zero _ w.hnD) w.hnN,natDegree_pow]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem affine_degree_span_eq_norm (z : (CurveAffineIntegers g c)) (hz : z≠0) :
    actualAffineIdealDegree g c (Ideal.span ({z} : Set (CurveAffineIntegers g c)))=
      (actualSectionNorm g c (Fact.out : c≠0) z).natDegree := by
  let E := quadraticAffineIntegralEquiv g c (Fact.out : c≠0)
  have hmain (u : (CurveAffineIntegers g c)) (hB : (E.symm u).im≠0) :
      actualAffineIdealDegree g c (Ideal.span ({u} : Set (CurveAffineIntegers g c)))=
        (actualSectionNorm g c (Fact.out : c≠0) u).natDegree := by
    let k := (actualSectionNorm g c (Fact.out : c≠0) u).natDegree+g+1
    obtain ⟨w,hW,_⟩ := capped_rational_section_exists_from_norm_bound g k c u (by dsimp [k]; omega) hB
    have h := capped_section_affine_degree_norm g c k w
    unfold CappedRationalSection.ideal at h
    rwa [hW] at h
  by_cases hB : (E.symm z).im=0
  · have hA : (E.symm z).re≠0 := by
      intro ha
      have hs : E.symm z=0 := by ext <;> simp [ha,hB]
      exact hz (E.symm.injective (hs.trans (map_zero E.symm).symm))
    let A := (E.symm z).re
    let u := E.symm z
    have hzA : z=((algebraMap ℚ[X] (CurveAffineIntegers g c))) A := by
      have hh := quadraticAffineIntegralEquiv_pair g c (Fact.out : c≠0) u.re u.im
      change E u = ((algebraMap ℚ[X] (CurveAffineIntegers g c))) A+((algebraMap ℚ[X] (CurveAffineIntegers g c))) u.im*(yA (2*g+1) c) at hh
      have hz' : E u=z := E.apply_symm_apply z
      have hu : u.im=0 := hB
      rw [hz',hu,map_zero,zero_mul,add_zero] at hh
      exact hh
    have hy' : E ⟨0,1⟩=(yA (2*g+1) c) := by
      simpa only [map_zero,map_one,zero_add,one_mul] using
        quadraticAffineIntegralEquiv_pair g c (Fact.out : c≠0) 0 1
    have hy0 : (E.symm (yA (2*g+1) c)).im≠0 := by
      have hyy := congrArg (fun q : (CurveAffineIntegers g c) => (E.symm q).im) hy'
      simp only [RingEquiv.symm_apply_apply] at hyy
      exact hyy ▸ one_ne_zero
    have hyN : (yA (2*g+1) c)≠0 := fun h => hy0 (by simp [h])
    have hzY : E ⟨0,A⟩=z*(yA (2*g+1) c) := by
      have hh := quadraticAffineIntegralEquiv_pair g c (Fact.out : c≠0) 0 A
      simpa only [map_zero,zero_add,←hzA] using hh
    have hBz : (E.symm (z*(yA (2*g+1) c))).im≠0 := by
      have hh := congrArg (fun u : (CurveAffineIntegers g c) => (E.symm u).im) hzY
      simp only [RingEquiv.symm_apply_apply] at hh
      exact hh ▸ hA
    have h1 := hmain (yA (2*g+1) c) hy0
    have h2 := hmain (z*(yA (2*g+1) c)) hBz
    have hIz : (Ideal.span ({z} : Set (CurveAffineIntegers g c)))≠⊥ := fun h => hz (Ideal.span_singleton_eq_bot.mp h)
    have hIy : (Ideal.span ({(yA (2*g+1) c)} : Set (CurveAffineIntegers g c)))≠⊥ := fun h => hyN (Ideal.span_singleton_eq_bot.mp h)
    have hMul : actualAffineIdealDegree g c (Ideal.span ({z*(yA (2*g+1) c)} : Set (CurveAffineIntegers g c))) =
        actualAffineIdealDegree g c (Ideal.span ({z} : Set (CurveAffineIntegers g c)))+
        actualAffineIdealDegree g c (Ideal.span ({(yA (2*g+1) c)} : Set (CurveAffineIntegers g c))) := by
      rw [←Ideal.span_singleton_mul_span_singleton]
      exact actual_affine_ideal_degree_mul g c _ _ hIz hIy
    have hN := actual_section_norm_degree_mul g c (Fact.out : c≠0) z (yA (2*g+1) c) hz hyN
    omega
  · exact hmain z hB
end DotFaltMumford
end

-- FaltActualAffineDivisorBasics
section
open scoped nonZeroDivisors BigOperators
open UniqueFactorizationMonoid IsDedekindDomain
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
abbrev ActualAffineDivisor := (HeightOneSpectrum (CurveAffineIntegers g c)) →₀ ℤ
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
def intZsmulHom {G : Type*} [AddCommGroup G] (x : G) : ℤ →+ G where
  toFun n := n • x
  map_zero' := zero_zsmul _
  map_add' a b := add_zsmul _ _ _
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def affineDivisorDegree : ActualAffineDivisor g c →+ ℤ :=
  Finsupp.liftAddHom (fun p : (HeightOneSpectrum (CurveAffineIntegers g c)) => intZsmulHom (Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ p.asIdeal):ℤ))
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable abbrev ActualDegreeZeroAffineDivisor := (affineDivisorDegree g c).ker
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def affineDivisorClass : ActualAffineDivisor g c →+ Additive (ClassGroup (CurveAffineIntegers g c)) :=
  Finsupp.liftAddHom (fun p : (HeightOneSpectrum (CurveAffineIntegers g c)) => intZsmulHom (Additive.ofMul
    (ClassGroup.mk0 ⟨p.asIdeal,mem_nonZeroDivisors_iff_ne_zero.mpr p.ne_bot⟩)))
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def affinePrimeDivisor (P : Ideal (CurveAffineIntegers g c)) : ActualAffineDivisor g c := by
  classical
  exact if hP : Prime P then Finsupp.single
    (⟨P,Ideal.isPrime_iff_bot_or_prime.mpr (Or.inr hP),hP.ne_zero⟩ : (HeightOneSpectrum (CurveAffineIntegers g c))) 1 else 0
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def affineDivisorOfIdeal (I : Ideal (CurveAffineIntegers g c)) : ActualAffineDivisor g c :=
  ((normalizedFactors I).map (affinePrimeDivisor g c)).sum
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_divisor_of_ideal_mul (I J : Ideal (CurveAffineIntegers g c)) (hI : I≠⊥) (hJ : J≠⊥) :
    affineDivisorOfIdeal g c (I*J)=affineDivisorOfIdeal g c I+affineDivisorOfIdeal g c J := by
  unfold affineDivisorOfIdeal
  rw [normalizedFactors_mul hI hJ,Multiset.map_add,Multiset.sum_add]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_prime_divisor_degree (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P) :
    affineDivisorDegree g c (affinePrimeDivisor g c P)=(Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ P):ℤ) := by
  simp only [affinePrimeDivisor,dif_pos hP,affineDivisorDegree,Finsupp.liftAddHom_apply_single,
    intZsmulHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,one_zsmul]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_divisor_of_ideal_degree (I : Ideal (CurveAffineIntegers g c)) :
    affineDivisorDegree g c (affineDivisorOfIdeal g c I)=(actualAffineIdealDegree g c I:ℤ) := by
  unfold affineDivisorOfIdeal actualAffineIdealDegree
  rw [map_multiset_sum,Multiset.map_map,Nat.cast_multiset_sum,Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro p hp
  exact affine_prime_divisor_degree g c p (prime_of_normalized_factor _ hp)
end DotFaltMumford
end

-- FaltAdelicAffinePrimePairKernel
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped Padic BigOperators
namespace DotFaltMumford
open DotFaltActualTensorJet
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem local_graph_distance_comm {K : Type*} [NormedField K]
    (g : ℕ) (a b x y : K) :
    localProjectiveGraphDistance g a b x y=localProjectiveGraphDistance g x y a b := by
  unfold localProjectiveGraphDistance
  have h (i j : WedgeCoords g) :
      ‖powOrdinate g a b i*powOrdinate g x y j-powOrdinate g a b j*powOrdinate g x y i‖ =
      ‖powOrdinate g x y i*powOrdinate g a b j-powOrdinate g x y j*powOrdinate g a b i‖ := by
    rw [show powOrdinate g a b i*powOrdinate g x y j-powOrdinate g a b j*powOrdinate g x y i =
      -(powOrdinate g x y i*powOrdinate g a b j-powOrdinate g x y j*powOrdinate g a b i) by ring,norm_neg]
  let u := fun ij : WedgeCoords g × WedgeCoords g =>
    ‖powOrdinate g a b ij.1*powOrdinate g x y ij.2-powOrdinate g a b ij.2*powOrdinate g x y ij.1‖
  let w := fun ij : WedgeCoords g × WedgeCoords g =>
    ‖powOrdinate g x y ij.1*powOrdinate g a b ij.2-powOrdinate g x y ij.2*powOrdinate g a b ij.1‖
  have hs : Finset.univ.sup' Finset.univ_nonempty u=Finset.univ.sup' Finset.univ_nonempty w :=
    Finset.sup'_congr Finset.univ_nonempty rfl (fun ij _ => h ij.1 ij.2)
  exact congrArg₂ (·/·) hs (mul_comm _ _)
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem multiset_double_sum_comm {X Y : Type*} (A : Multiset X) (B : Multiset Y) (F : X → Y → ℝ) :
    (A.map (fun a => (B.map (F a)).sum)).sum =
      (B.map (fun b => (A.map (fun a => F a b)).sum)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    rw [Multiset.sum_map_add,ih]
variable {g : ℕ} [Fact (Odd (2*g+1))] {c : ℚ} [Fact (c≠0)]
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
variable {K : Type} [NormedField K] [CharZero K]
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def localActualAffinePrimePair (P Q : Ideal (CurveAffineIntegers g c)) : ℝ :=
  (((actualClosedOrbitPoints (K:=K) g c P)).map (fun x =>
    ((actualClosedOrbitPoints (K:=K) g c Q).map (fun y =>
      -Real.log (localProjectiveGraphDistance g x.1 x.2 y.1 y.2))).sum)).sum
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem local_actual_affine_prime_pair_comm (P Q : Ideal (CurveAffineIntegers g c)) :
    localActualAffinePrimePair (K:=K) P Q=localActualAffinePrimePair (K:=K) Q P := by
  unfold localActualAffinePrimePair
  rw [multiset_double_sum_comm]
  congr 1
  apply Multiset.map_congr rfl
  intro y _
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  rw [local_graph_distance_comm]
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def actualAffinePrimePairFinite (p : ℕ) (P Q : Ideal (CurveAffineIntegers g c)) : ℝ :=
  if h : p.Prime then
    letI : Fact p.Prime := ⟨h⟩
    localActualAffinePrimePair (K:=PadicAlgCl p) P Q
  else 0
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def actualAdelicAffinePrimePair (P Q : Ideal (CurveAffineIntegers g c)) : ℝ :=
  localActualAffinePrimePair (K:=ℂ) P Q + ∑ᶠ p : ℕ,actualAffinePrimePairFinite p P Q
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem actual_adelic_affine_prime_pair_comm (P Q : Ideal (CurveAffineIntegers g c)) :
    actualAdelicAffinePrimePair P Q=actualAdelicAffinePrimePair Q P := by
  have hf (p : ℕ) : actualAffinePrimePairFinite p P Q=actualAffinePrimePairFinite p Q P := by
    unfold actualAffinePrimePairFinite
    split
    · exact local_actual_affine_prime_pair_comm P Q
    · rfl
  unfold actualAdelicAffinePrimePair
  exact congrArg₂ (·+·) (local_actual_affine_prime_pair_comm P Q)
    (congrArg finsum (funext hf))
end DotFaltMumford
end

-- FaltRawAdelicAffineDivisorPair
section
open IsDedekindDomain
open scoped BigOperators
namespace DotFaltMumford
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def finsuppBilinearKernel {I : Type*} (f : I → I → ℝ) :
    (I →₀ ℤ) →+ (I →₀ ℤ) →+ ℝ :=
  Finsupp.liftAddHom (fun p => intZsmulHom
    (Finsupp.liftAddHom (fun q => intZsmulHom (f p q))))
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem finsupp_bilinear_kernel_apply {I : Type*} (f : I → I → ℝ) (x y : I →₀ ℤ) :
    finsuppBilinearKernel f x y = ∑ p∈x.support,∑ q∈y.support,
      (x p:ℝ)*(y q:ℝ)*f p q := by
  let Ev : ((I →₀ ℤ) →+ ℝ) →+ ℝ :=
    ⟨⟨fun F => F y,rfl⟩,fun _ _ => rfl⟩
  unfold finsuppBilinearKernel
  rw [Finsupp.liftAddHom_apply,Finsupp.sum]
  change Ev (∑ p ∈ x.support, intZsmulHom
    (Finsupp.liftAddHom (fun q => intZsmulHom (f p q))) (x p))=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  change x p • Finsupp.liftAddHom (fun q => intZsmulHom (f p q)) y = _
  rw [Finsupp.liftAddHom_apply,Finsupp.sum,zsmul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  change (x p:ℝ)*(y q • f p q)=(x p:ℝ)*(y q:ℝ)*f p q
  rw [zsmul_eq_mul,mul_assoc]
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem finsupp_bilinear_kernel_comm {I : Type*} (f : I → I → ℝ) (h : ∀ p q,f p q=f q p)
    (x y : I →₀ ℤ) : finsuppBilinearKernel f x y=finsuppBilinearKernel f y x := by
  rw [finsupp_bilinear_kernel_apply,finsupp_bilinear_kernel_apply,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  rw [h p q,mul_comm (x p:ℝ)]
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def rawAdelicAffineDivisorPair :
    ActualAffineDivisor g c →+ ActualAffineDivisor g c →+ ℝ :=
  finsuppBilinearKernel (fun p q : HeightOneSpectrum (CurveAffineIntegers g c) => actualAdelicAffinePrimePair p.asIdeal q.asIdeal)
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem raw_adelic_affine_divisor_pair_comm (A B : ActualAffineDivisor g c) :
    rawAdelicAffineDivisorPair g c A B=rawAdelicAffineDivisorPair g c B A :=
  by
    unfold rawAdelicAffineDivisorPair
    apply finsupp_bilinear_kernel_comm
    intro p q
    exact actual_adelic_affine_prime_pair_comm p.asIdeal q.asIdeal
end DotFaltMumford
end

-- FaltActualPrimeProjectedAnnihilator
section
open Polynomial IsDedekindDomain
open scoped BigOperators
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) (hc : c≠0)
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 200000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem actual_prime_projected_annihilator (hc : c≠0) (v : HeightOneSpectrum (CurveAffineIntegers g c)) :
    ∃ p : ℚ[X],p.Monic ∧ p.natDegree≤Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ v.asIdeal) ∧ (algebraMap ℚ[X] (CurveAffineIntegers g c)) p∈v.asIdeal := by
  let E := (CurveAffineIntegers g c) ⧸ v.asIdeal
  letI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  letI : Field E := Ideal.Quotient.field v.asIdeal
  letI : Module.Finite ℚ E := affine_prime_residue_finite g c hc v
  let φ : ℚ[X] →ₐ[ℚ] E := (Ideal.Quotient.mkₐ ℚ v.asIdeal).comp (IsScalarTower.toAlgHom ℚ ℚ[X] (CurveAffineIntegers g c))
  let x := φ X
  have hx : IsIntegral ℚ x := IsAlgebraic.isIntegral (IsAlgebraic.of_finite ℚ x)
  have hφ : aeval x=φ := by apply Polynomial.algHom_ext; simp [x]
  refine ⟨minpoly ℚ x,minpoly.monic hx,minpoly.natDegree_le x,?_⟩
  have hr : φ (minpoly ℚ x)=0 := by rw [←hφ,minpoly.aeval]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hr
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_projected_polynomial_avoiding_finite_set (hc : c≠0) (T : Finset (HeightOneSpectrum (CurveAffineIntegers g c))) :
    ∃ b : ℚ[X],b≠0 ∧ ∀ v∈T,(algebraMap ℚ[X] (CurveAffineIntegers g c)) b∈v.asIdeal := by
  classical
  choose P hP _ hm using fun v : HeightOneSpectrum (CurveAffineIntegers g c) => actual_prime_projected_annihilator g c hc v
  let B := ∏ v∈T,P v
  refine ⟨B,Finset.prod_ne_zero_iff.mpr (fun v _ => (hP v).ne_zero),?_⟩
  intro v hv
  have he : (algebraMap ℚ[X] (CurveAffineIntegers g c)) (P v)∣(algebraMap ℚ[X] (CurveAffineIntegers g c)) B := map_dvd (algebraMap ℚ[X] (CurveAffineIntegers g c)) (Finset.dvd_prod_of_mem P hv)
  obtain ⟨a,ha⟩ := he
  rw [ha]
  exact v.asIdeal.mul_mem_right a (hm v)
end DotFaltMumford
end

-- FaltActualInfinityReplacementDivisor
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
namespace DotFaltMumford
open DotFaltIncidence DotFaltAffineIntegral
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualXMove (a : ℚ) : (CurveAffineIntegers g c) := (algebraMap ℚ[X] (CurveAffineIntegers g c)) (X-C a)
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualYMove (b : ℚ) : (CurveAffineIntegers g c) := (algebraMap ℚ[X] (CurveAffineIntegers g c)) (-C b)+(yA (2*g+1) c)
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_x_move_ne_zero (a : ℚ) : actualXMove g c a≠0 := by
  let E := quadraticAffineIntegralEquiv g c (Fact.out : c≠0)
  have hx : E ⟨X-C a,0⟩=actualXMove g c a := by
    simpa only [E,actualXMove,map_zero,zero_mul,add_zero] using
      quadraticAffineIntegralEquiv_pair g c (Fact.out : c≠0) (X-C a) 0
  intro hz
  have hh := E.injective (hx.trans (hz.trans (map_zero E).symm))
  exact X_sub_C_ne_zero a (congrArg QuadraticAlgebra.re hh)
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_y_move_ne_zero (b : ℚ) : actualYMove g c b≠0 := by
  let E := quadraticAffineIntegralEquiv g c (Fact.out : c≠0)
  have hx : E ⟨-C b,1⟩=actualYMove g c b := by
    simpa only [E,actualYMove,map_one,one_mul] using
      quadraticAffineIntegralEquiv_pair g c (Fact.out : c≠0) (-C b) 1
  intro hz
  have hh := E.injective (hx.trans (hz.trans (map_zero E).symm))
  exact one_ne_zero (congrArg QuadraticAlgebra.im hh)
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_x_move_norm_degree (a : ℚ) :
    (actualSectionNorm g c (Fact.out : c≠0) (actualXMove g c a)).natDegree=2 := by
  have h := actual_section_weight_eq_norm_degree g c (Fact.out : c≠0) (X-C a) 0
  dsimp only at h
  simp only [map_zero,zero_mul,add_zero] at h
  rw [actualXMove,h]
  simp [sectionPoleWeight,natDegree_X_sub_C]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_y_move_norm_degree (b : ℚ) :
    (actualSectionNorm g c (Fact.out : c≠0) (actualYMove g c b)).natDegree=2*g+1 := by
  have h := actual_section_weight_eq_norm_degree g c (Fact.out : c≠0) (-C b) 1
  dsimp only at h
  simp only [map_one,one_mul] at h
  rw [actualYMove,h]
  simp [sectionPoleWeight,natDegree_C]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualInfinityReplacement (a b : ℚ) : ActualAffineDivisor g c :=
  affineDivisorOfIdeal g c (Ideal.span {actualYMove g c b}) -
    g • affineDivisorOfIdeal g c (Ideal.span {actualXMove g c a})
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_infinity_replacement_degree_one (a b : ℚ) :
    affineDivisorDegree g c (actualInfinityReplacement g c a b)=1 := by
  unfold actualInfinityReplacement
  rw [map_sub,map_nsmul,affine_divisor_of_ideal_degree,affine_divisor_of_ideal_degree,
    affine_degree_span_eq_norm g c _ (actual_y_move_ne_zero g c b),
    affine_degree_span_eq_norm g c _ (actual_x_move_ne_zero g c a),
    actual_y_move_norm_degree,actual_x_move_norm_degree]
  push_cast
  simp only [nsmul_eq_mul]
  ring
end DotFaltMumford
end

-- FaltActualAffineDivisorClass
section
open scoped nonZeroDivisors
open UniqueFactorizationMonoid IsDedekindDomain
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_prime_divisor_class (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P) :
    affineDivisorClass g c (affinePrimeDivisor g c P)=Additive.ofMul
      (ClassGroup.mk0 ⟨P,mem_nonZeroDivisors_iff_ne_zero.mpr hP.ne_zero⟩) := by
  simp only [affinePrimeDivisor,dif_pos hP,affineDivisorClass,Finsupp.liftAddHom_apply_single,
    intZsmulHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,one_zsmul]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem class_of_affine_divisor_of_ideal (I : Ideal (CurveAffineIntegers g c)) (hI : I≠⊥) :
    affineDivisorClass g c (affineDivisorOfIdeal g c I)=
      Additive.ofMul (ClassGroup.mk0 ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩) := by
  classical
  have hT (T : Multiset (Ideal (CurveAffineIntegers g c))) (ht : ∀ p∈T,Prime p) :
      (T.prod : Ideal (CurveAffineIntegers g c))≠0 := by
    apply Multiset.prod_ne_zero
    exact fun hz => (ht 0 hz).ne_zero rfl
  have hf (T : Multiset (Ideal (CurveAffineIntegers g c))) (ht : ∀ p∈T,Prime p) :
      affineDivisorClass g c ((T.map (affinePrimeDivisor g c)).sum)=
        Additive.ofMul (ClassGroup.mk0 ⟨T.prod,mem_nonZeroDivisors_iff_ne_zero.mpr (hT T ht)⟩) := by
    induction T using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero,Multiset.sum_zero,map_zero]
      exact (congrArg Additive.ofMul (map_one ClassGroup.mk0)).symm
    | cons a T ih =>
      let A : (Ideal (CurveAffineIntegers g c))⁰ := ⟨a,mem_nonZeroDivisors_iff_ne_zero.mpr (ht a (by simp)).ne_zero⟩
      have hts : ∀ p∈T,Prime p := fun p hp => ht p (Multiset.mem_cons_of_mem hp)
      let B : (Ideal (CurveAffineIntegers g c))⁰ := ⟨T.prod,mem_nonZeroDivisors_iff_ne_zero.mpr (hT T hts)⟩
      rw [Multiset.map_cons,Multiset.sum_cons,map_add,affine_prime_divisor_class g c a (ht a (by simp)),ih hts]
      change Additive.ofMul (ClassGroup.mk0 A*ClassGroup.mk0 B)=_
      rw [←map_mul]
      congr 2
      exact Subtype.ext (Multiset.prod_cons a T).symm
  have h := hf (normalizedFactors I) (fun p hp => prime_of_normalized_factor _ hp)
  have he : (⟨(normalizedFactors I).prod,mem_nonZeroDivisors_iff_ne_zero.mpr
      (hT _ (fun p hp => prime_of_normalized_factor _ hp))⟩ : (Ideal (CurveAffineIntegers g c))⁰) =
      ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩ :=
    Subtype.ext (Ideal.prod_normalizedFactors_eq_self hI)
  rw [he] at h
  exact h
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_principal_divisor_class_zero (z : (CurveAffineIntegers g c)) (hz : z≠0) :
    affineDivisorClass g c (affineDivisorOfIdeal g c (Ideal.span {z}))=0 := by
  have hI : (Ideal.span ({z} : Set (CurveAffineIntegers g c)))≠⊥ := fun h => hz (Ideal.span_singleton_eq_bot.mp h)
  rw [class_of_affine_divisor_of_ideal g c _ hI]
  apply congrArg Additive.ofMul
  exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨z,rfl⟩⟩
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_infinity_replacement_class_zero (a b : ℚ) :
    affineDivisorClass g c (actualInfinityReplacement g c a b)=0 := by
  unfold actualInfinityReplacement
  rw [map_sub,map_nsmul,affine_principal_divisor_class_zero g c _ (actual_y_move_ne_zero g c b),
    affine_principal_divisor_class_zero g c _ (actual_x_move_ne_zero g c a)]
  simp
end DotFaltMumford
end

-- FaltActualDegreeZeroClassSurjective
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped nonZeroDivisors BigOperators
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_prime_divisor_coeff (Q : Ideal (CurveAffineIntegers g c)) (p : (HeightOneSpectrum (CurveAffineIntegers g c))) :
    affinePrimeDivisor g c Q p=(if Q=p.asIdeal then (1:ℤ) else 0) := by
  classical
  by_cases hQ : Prime Q
  · let v : (HeightOneSpectrum (CurveAffineIntegers g c)) := ⟨Q,Ideal.isPrime_iff_bot_or_prime.mpr (Or.inr hQ),hQ.ne_zero⟩
    have he : v=p ↔ Q=p.asIdeal := ⟨fun h => congrArg HeightOneSpectrum.asIdeal h,fun h => HeightOneSpectrum.ext (show v.asIdeal=p.asIdeal from h)⟩
    simp only [affinePrimeDivisor,dif_pos hQ]
    change Finsupp.single v (1:ℤ) p=_
    rw [Finsupp.single_apply,he]
    by_cases hEq : Q=p.asIdeal <;> simp [hEq]
  · have hp : Q≠p.asIdeal := fun he => hQ (he.symm ▸ p.prime)
    simp only [affinePrimeDivisor,dif_neg hQ,Finsupp.zero_apply,if_neg hp]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_divisor_of_ideal_coeff (I : Ideal (CurveAffineIntegers g c)) (p : (HeightOneSpectrum (CurveAffineIntegers g c))) :
    affineDivisorOfIdeal g c I p=((normalizedFactors I).count p.asIdeal:ℤ) := by
  classical
  let T := normalizedFactors I
  change ((T.map (affinePrimeDivisor g c)).sum) p=(T.count p.asIdeal:ℤ)
  induction T using Multiset.induction_on with
  | empty => simp
  | cons Q T ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Finsupp.add_apply,affine_prime_divisor_coeff,ih,Multiset.count_cons]
    by_cases h : Q=p.asIdeal
    · simp [h,add_comm]
    · simp [h,Ne.symm h]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_divisor_of_ideal_nonzero_coeff_ideal_le (I : Ideal (CurveAffineIntegers g c)) (p : (HeightOneSpectrum (CurveAffineIntegers g c)))
    (hI : I≠⊥) (hp : affineDivisorOfIdeal g c I p≠0) : I≤p.asIdeal := by
  classical
  rw [affine_divisor_of_ideal_coeff] at hp
  have hn : (normalizedFactors I).count p.asIdeal≠0 := by exact_mod_cast hp
  have hmem := Multiset.count_pos.mp (Nat.pos_of_ne_zero hn)
  have hD := Multiset.dvd_prod hmem
  rw [Ideal.prod_normalizedFactors_eq_self hI] at hD
  exact Ideal.dvd_iff_le.mp hD
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem affine_divisor_of_ideal_disjoint_of_projection_avoidance (I : Ideal (CurveAffineIntegers g c)) (P Q : ℚ[X])
    (hI : I≠⊥) (hP : (algebraMap ℚ[X] (CurveAffineIntegers g c)) P∈I) (hCop : IsCoprime P Q) (v : (HeightOneSpectrum (CurveAffineIntegers g c)))
    (hQ : (algebraMap ℚ[X] (CurveAffineIntegers g c)) Q∈v.asIdeal) :
    affineDivisorOfIdeal g c I v=0 := by
  by_contra hn
  have hPI := affine_divisor_of_ideal_nonzero_coeff_ideal_le g c I v hI hn hP
  obtain ⟨a,b,hh⟩ := hCop
  have he := congrArg ((algebraMap ℚ[X] (CurveAffineIntegers g c))) hh
  simp only [map_add,map_mul,map_one] at he
  have hm := v.asIdeal.add_mem (v.asIdeal.mul_mem_left ((algebraMap ℚ[X] (CurveAffineIntegers g c)) a) hPI)
    (v.asIdeal.mul_mem_left ((algebraMap ℚ[X] (CurveAffineIntegers g c)) b) hQ)
  have h1 : (1:(CurveAffineIntegers g c))∈v.asIdeal := he ▸ hm
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem degree_zero_affine_divisor_class_surjective :
    Function.Surjective ((affineDivisorClass g c).comp (affineDivisorDegree g c).ker.subtype) := by
  intro γ
  obtain ⟨I,hI⟩ := ClassGroup.mk0_surjective (Additive.toMul γ)
  let A := affineDivisorOfIdeal g c I.val
  let Z := actualInfinityReplacement g c 0 0
  let B := A-(affineDivisorDegree g c A) • Z
  have hB : B∈(affineDivisorDegree g c).ker := by
    change affineDivisorDegree g c B=0
    simp [B,map_sub,map_zsmul,Z,actual_infinity_replacement_degree_one,zsmul_one]
  refine ⟨⟨B,hB⟩,?_⟩
  change affineDivisorClass g c B=γ
  rw [show B=A-(affineDivisorDegree g c A) • Z from rfl,map_sub,map_zsmul,
    show affineDivisorClass g c Z=0 from actual_infinity_replacement_class_zero g c 0 0,smul_zero,sub_zero]
  have hI0 : (I.val : Ideal (CurveAffineIntegers g c))≠⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  rw [show A=affineDivisorOfIdeal g c I.val from rfl,class_of_affine_divisor_of_ideal g c I.val hI0]
  exact congrArg Additive.ofMul hI
end DotFaltMumford
end

-- FaltCommonSectionShift
section
open Polynomial Set
namespace DotFaltReciprocity
variable {K : Type*} [Field K] [Infinite K]
theorem exists_common_linear_shift_nonzero_ordinate
    (A B C₀ D : K[X]) (hAB : A≠0 ∨ B≠0) (hCD : C₀≠0 ∨ D≠0) (E : Finset K) :
    ∃ t : K, t∉E ∧ A-C t*B≠0 ∧ C₀-C t*D≠0 := by
  classical
  have hfin (P Q : K[X]) (h : P≠0 ∨ Q≠0) :
      {t : K | P-C t*Q=0}.Finite := by
    by_cases hQ : Q=0
    · have hP := h.resolve_right (fun h' => h' hQ)
      simpa [hQ,hP] using (Set.finite_empty : (∅ : Set K).Finite)
    · by_cases hex : ∃ t : K,P-C t*Q=0
      · obtain ⟨t,ht⟩ := hex
        apply (Set.finite_singleton t).subset
        intro u hu
        have hPu : P=C u*Q := sub_eq_zero.mp hu
        have hPt : P=C t*Q := sub_eq_zero.mp ht
        exact C_injective (mul_right_cancel₀ hQ (hPu.symm.trans hPt))
      · have hw : {t : K | P-C t*Q=0}=∅ := by ext t; simp only [mem_setOf_eq,mem_empty_iff_false]; exact iff_false_intro (fun h => hex ⟨t,h⟩)
        rw [hw]
        exact Set.finite_empty
  let bad := (↑E : Set K)∪({t : K | A-C t*B=0}∪{t : K | C₀-C t*D=0})
  have hbad : bad.Finite := E.finite_toSet.union ((hfin A B hAB).union (hfin C₀ D hCD))
  obtain ⟨t,htF⟩ := Finset.exists_notMem hbad.toFinset
  have ht : t∉bad := by simpa using htF
  exact ⟨t,fun h => ht (Or.inl h),fun h => ht (Or.inr (Or.inl h)),fun h => ht (Or.inr (Or.inr h))⟩
end DotFaltReciprocity
end

-- FaltCommonShiftActualPrimes
section
open Polynomial IsDedekindDomain
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltReciprocity DotFaltIncidence
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem ordinate_shift_bad_parameters_finite (v : HeightOneSpectrum (CurveAffineIntegers g c)) :
    {t : ℚ | (yA (2*g+1) c)-algebraMap ℚ (CurveAffineIntegers g c) t∈v.asIdeal}.Finite := by
  letI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  letI : Field ((CurveAffineIntegers g c) ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let q : (CurveAffineIntegers g c) →ₐ[ℚ] ((CurveAffineIntegers g c) ⧸ v.asIdeal) := Ideal.Quotient.mkₐ ℚ v.asIdeal
  have he (t : ℚ) : (yA (2*g+1) c)-algebraMap ℚ (CurveAffineIntegers g c) t∈v.asIdeal ↔ q (yA (2*g+1) c)=algebraMap ℚ ((CurveAffineIntegers g c) ⧸ v.asIdeal) t := by
    rw [←Ideal.Quotient.eq_zero_iff_mem]
    change q ((yA (2*g+1) c)-algebraMap ℚ (CurveAffineIntegers g c) t)=0 ↔ _
    rw [map_sub,q.commutes,sub_eq_zero]
  by_cases h : ∃ t : ℚ,(yA (2*g+1) c)-algebraMap ℚ (CurveAffineIntegers g c) t∈v.asIdeal
  · obtain ⟨t,ht⟩ := h
    apply (Set.finite_singleton t).subset
    intro u hu
    exact Set.mem_singleton_iff.mpr ((algebraMap ℚ ((CurveAffineIntegers g c) ⧸ v.asIdeal)).injective
      (((he u).mp hu).symm.trans ((he t).mp ht)))
  · have hE : {t : ℚ | (yA (2*g+1) c)-algebraMap ℚ (CurveAffineIntegers g c) t∈v.asIdeal}=∅ := by
      ext t
      exact iff_false_intro (fun ht => h ⟨t,ht⟩)
    rw [hE]
    exact Set.finite_empty
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem exists_common_shift_avoiding_actual_primes (T : Finset (HeightOneSpectrum (CurveAffineIntegers g c)))
    (A B C D : ℚ[X]) (hAB : A≠0 ∨ B≠0) (hCD : C≠0 ∨ D≠0) :
    ∃ t : ℚ, (∀ v∈T,(yA (2*g+1) c)-algebraMap ℚ (CurveAffineIntegers g c) t∉v.asIdeal) ∧
      A-Polynomial.C t*B≠0 ∧ C-Polynomial.C t*D≠0 := by
  classical
  let S := ⋃ v∈(↑T : Set (HeightOneSpectrum (CurveAffineIntegers g c))), {t : ℚ | (yA (2*g+1) c)-algebraMap ℚ (CurveAffineIntegers g c) t∈v.asIdeal}
  have hS : S.Finite := T.finite_toSet.biUnion (fun v _ => ordinate_shift_bad_parameters_finite g c v)
  obtain ⟨t,ht,h₁,h₂⟩ :=
    exists_common_linear_shift_nonzero_ordinate A B C D hAB hCD hS.toFinset
  refine ⟨t,fun v hv hv' => ht (hS.mem_toFinset.mpr ?_),h₁,h₂⟩
  exact Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hv,hv'⟩⟩
end DotFaltMumford
end

-- FaltActualBoundedEffectiveMoving
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped nonZeroDivisors BigOperators
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltIncidence
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem polynomial_into_actual_affine_injective : Function.Injective ((algebraMap ℚ[X] (CurveAffineIntegers g c))) := by
  intro A B h
  let E := quadraticAffineIntegralEquiv g c (Fact.out : c≠0)
  have he (P : ℚ[X]) : E ⟨P,0⟩=(algebraMap ℚ[X] (CurveAffineIntegers g c)) P := by
    simpa only [E,map_zero,zero_mul,add_zero] using
      quadraticAffineIntegralEquiv_pair g c (Fact.out : c≠0) P 0
  exact congrArg QuadraticAlgebra.re (E.injective ((he A).trans (h.trans (he B).symm)))
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_affine_ideal_degree_le_of_dvd (I J : Ideal (CurveAffineIntegers g c)) (hJ : J≠⊥)
    (hIJ : I∣J) : actualAffineIdealDegree g c I≤actualAffineIdealDegree g c J := by
  obtain ⟨Q,hQ⟩ := hIJ
  have hi : I≠0 := fun h => hJ (by rw [hQ,h,zero_mul]; rfl)
  have hq : Q≠0 := fun h => hJ (by rw [hQ,h,mul_zero]; rfl)
  rw [hQ,actual_affine_ideal_degree_mul g c I Q hi hq]
  exact Nat.le_add_right _ _
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_affine_span_poly_degree (q : ℚ[X]) (hq : q≠0) :
    actualAffineIdealDegree g c (Ideal.span ({(algebraMap ℚ[X] (CurveAffineIntegers g c)) q} : Set (CurveAffineIntegers g c)))=2*q.natDegree := by
  have h : (algebraMap ℚ[X] (CurveAffineIntegers g c)) q≠0 := fun he => hq (polynomial_into_actual_affine_injective g c (he.trans (map_zero _).symm))
  rw [affine_degree_span_eq_norm g c _ h]
  have hNorm := actual_section_weight_eq_norm_degree g c (Fact.out : c≠0) q 0
  dsimp only at hNorm
  simp only [map_zero,zero_mul,add_zero] at hNorm
  rw [hNorm]
  simp [sectionPoleWeight]
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem bounded_effective_representative_avoiding (T : Finset (HeightOneSpectrum (CurveAffineIntegers g c))) (γ : ClassGroup (CurveAffineIntegers g c)) :
    ∃ I : Ideal (CurveAffineIntegers g c), I≠⊥ ∧ actualAffineIdealDegree g c I≤2*(2*g+1) ∧
      affineDivisorClass g c (affineDivisorOfIdeal g c I)=Additive.ofMul γ ∧
      ∀ v∈T,affineDivisorOfIdeal g c I v=0 := by
  obtain ⟨b,hB,hTest⟩ := exists_projected_polynomial_avoiding_finite_set g c (Fact.out : c≠0) T
  obtain ⟨q,V,hq,hdeg,_,hdiv,hCop,hcl⟩ := bounded_moving_representative g c (Fact.out : c≠0) b hB γ
  let I := primitiveAffineIdeal g c q V
  have hI : I≠⊥ := mem_nonZeroDivisors_iff_ne_zero.mp (primitiveAffineIdealUnit g c (Fact.out : c≠0) q V).property
  have hiq : (algebraMap ℚ[X] (CurveAffineIntegers g c)) q∈I := Ideal.subset_span (by simp [I,primitiveAffineIdeal])
  have hdvd := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hiq)
  have hn : (Ideal.span ({(algebraMap ℚ[X] (CurveAffineIntegers g c)) q} : Set (CurveAffineIntegers g c)))≠⊥ := fun h => hq.ne_zero
    (polynomial_into_actual_affine_injective g c ((Ideal.span_singleton_eq_bot.mp h).trans (map_zero (algebraMap ℚ[X] (CurveAffineIntegers g c))).symm))
  have hIdeg := actual_affine_ideal_degree_le_of_dvd g c I _ hn hdvd
  rw [actual_affine_span_poly_degree g c q hq.ne_zero] at hIdeg
  refine ⟨I,hI,hIdeg.trans (Nat.mul_le_mul_left _ hdeg),?_,?_⟩
  · rw [class_of_affine_divisor_of_ideal g c I hI]
    exact congrArg Additive.ofMul hcl
  · exact fun v hv => affine_divisor_of_ideal_disjoint_of_projection_avoidance g c I q b hI hiq hCop v (hTest v hv)
end DotFaltMumford
end
