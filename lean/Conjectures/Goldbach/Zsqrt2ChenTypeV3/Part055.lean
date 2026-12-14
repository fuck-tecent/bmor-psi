import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part054
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part013

section
namespace RootTwoDot.HinzMitsuiHeatGlobalQuadrature
open Set MeasureTheory HinzMitsuiHeatWeight HinzMitsuiHeatScalars HinzMitsuiHeatIntegrable
  HinzMitsuiHeatTiling HinzMitsuiHeatGridShell HinzMitsuiHeatShellAssembly
  HinzMitsuiHeatGoldenCell HinzMitsuiHeatRemoteEnvelope HinzMitsuiHeatQuadratureAssembly

theorem heatWeight_norm_le {P τ : ℝ} (hτ : 0≤τ) (x : ℝ×ℝ) :
    ‖heatWeight P τ x‖≤3 := by
  by_cases h : 0<x.1 ∧ 0<x.2
  · have hex : Real.exp (-τ*(x.1*x.2))≤1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) (mul_nonneg h.1.le h.2.le))
    rw [heatWeight,ite_eq_left h,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa only [mul_one] using mul_le_mul (bump_norm _) hex (Real.exp_pos _).le (by norm_num)
  · simp [heatWeight,h]

private theorem square_mass (m : ℝ) (hm : 0<m) :
    ((volume : Measure (ℝ×ℝ)).restrict (Metric.closedBall 0 (m/2))).real univ = m^2 := by
  rw [←restrict_offsets,measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    offsets,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith : 0≤m/2-(-(m/2)))]
  ring

theorem near_sample_sub_average {P τ m : ℝ} (hτ : 0≤τ) (hm : 0<m)
    (A : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ)) (x : ℝ×ℝ) :
    let f := fun w ↦ heatWeight P τ (A w)
    ‖f x-cellAverage m f x‖ ≤ 6 := by
  let f := fun w ↦ heatWeight P τ (A w)
  let μ := (volume : Measure (ℝ×ℝ)).restrict (Metric.closedBall 0 (m/2))
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((isCompact_closedBall (0:ℝ×ℝ) (m/2)).measure_ne_top)
  have hi : ‖∫ v, f (x+v) ∂μ‖ ≤ 3*m^2 := by
    have h := norm_integral_le_of_norm_le_const (ae_of_all μ fun v ↦ heatWeight_norm_le (P:=P) hτ (A (x+v)))
    rwa [show μ.real univ = m^2 from square_mass m hm] at h
  have hcalc : ‖cellAverage m f x‖≤3 := by
    change ‖(∫ v, f (x+v) ∂μ)/m^2‖≤3
    rw [norm_div,Real.norm_of_nonneg (sq_nonneg m)]
    exact (div_le_iff₀ (sq_pos_of_pos hm)).mpr hi
  exact (norm_sub_le _ _).trans (by linarith [heatWeight_norm_le (P:=P) hτ (A x)])




theorem golden_heat_quadrature {r s τ m : ℝ}
    (hr : 1<r) (hrs : r≠s) (hτ : 0<τ) (hm : 0<m) {a : ℝ×ℝ}
    (ha₁ : a.1∈Icc 0 m) (ha₂ : a.2∈Icc 0 m) :
    let P := Real.log (r^2)
    let T := inverseBound r s
    let A := embeddingCLM r s
    let J := ⌈shape P T A+2⌉₊
    let f := fun x ↦ heatWeight P τ (A x)
    let sample := fun n : ℤ×ℤ ↦ f (center m a n)
    Summable sample ∧ ‖(∑' n, sample n)-(∫ x, f x)/m^2‖ ≤
      6*(2*(J:ℝ)+1)^2 + 8*envelopeConstant P T A*Real.log (1+(gaussianScale P T τ m)⁻¹) := by
  let P := Real.log (r^2)
  let T := inverseBound r s
  let A := embeddingCLM r s
  let J := ⌈shape P T A+2⌉₊
  let f := fun x ↦ heatWeight P τ (A x)
  let sample := fun n : ℤ×ℤ ↦ f (center m a n)
  let avg := fun n : ℤ×ℤ ↦ cellAverage m f (center m a n)
  let g := gaussianScale P T τ m
  let C := envelopeConstant P T A
  have hP : 0<P := Real.log_pos (by nlinarith)
  have hT : 0<T := inverseBound_pos _ _
  have hC : 0≤C := envelopeConstant_nonneg P hT.le A
  have hg : 0<g := by dsimp [g,gaussianScale,distanceScale]; positivity
  have hsum : HasSum avg ((∫ x, f x)/m^2) := by
    have hh := (hasSum_golden_heat_cell hr hrs hτ hm a).mul_left (m^2)⁻¹
    simpa only [avg,cellAverage,div_eq_mul_inv,mul_comm] using hh
  have hfar (n : ℤ×ℤ) (hn : n∉box J) : ‖sample n-avg n‖ ≤ C*gridEnvelope g n := by
    have hJ : J<gridRadius n := lt_of_not_ge (mt mem_box.mpr hn)
    have hJ' : (J:ℝ)<(gridRadius n:ℝ) := by exact_mod_cast hJ
    have hnum : shape P T A+2≤(gridRadius n:ℝ) := (Nat.le_ceil _).trans hJ'.le
    have hshape : 0≤shape P T A := by unfold shape; positivity
    have hi : 2≤gridRadius n := by
      have hi' : (2:ℝ)≤(gridRadius n:ℝ) := by linarith
      exact_mod_cast hi'
    exact remote_sample_sub_average hP hτ.le hT hm A (embeddingCLM_norm_lower hrs) ha₁ ha₂ hi hnum
  have hbound := grid_sum_sub_integral (J:=J) hg hC hsum
    (fun n _ ↦ near_sample_sub_average hτ.le hm A (center m a n)) hfar
  refine ⟨hbound.1,hbound.2.trans_eq ?_⟩
  change ((box J).card:ℝ)*6 + C*(8*Real.log (1+g⁻¹)) =
    6*(2*(J:ℝ)+1)^2 + 8*C*Real.log (1+g⁻¹)
  rw [box_card,Nat.cast_pow,Nat.cast_add,Nat.cast_mul]
  norm_num
  ring

end RootTwoDot.HinzMitsuiHeatGlobalQuadrature

end

section
namespace RootTwoDot.HinzMitsuiHeatResidues
open Set MeasureTheory
open HinzVaughan HinzMitsuiGridResidue HinzMitsuiFiniteAngle HinzMitsuiHeatGoldenCell
  HinzMitsuiHeatTiling HinzMitsuiHeatWeight HinzMitsuiHeatRemoteEnvelope
  HinzMitsuiHeatGlobalQuadrature
open scoped BigOperators Classical

noncomputable def residueHeat (r s τ : ℝ) (m : ℕ) (p : ZMod m × ZMod m) : ℝ :=
  ∑' n : ℤ×ℤ, heatWeight (Real.log (r^2)) τ (embeddingCLM r s (center m (p.1.val,p.2.val) n))

noncomputable def finiteGridHeat (r s τ : ℝ) (Q : Ideal GI) [Finite (GI ⧸ Q)]
    [NeZero (modulusCard Q)] (ψ : MulChar (GI ⧸ Q) ℂ) : ℂ :=
  ∑ p : ZMod (modulusCard Q) × ZMod (modulusCard Q),
    ψ (Ideal.Quotient.mk Q (⟨p.1.val,p.2.val⟩ : GI))*(residueHeat r s τ (modulusCard Q) p:ℂ)




theorem finiteGridHeat_bound {r s τ : ℝ} (hr : 1<r) (hrs : r≠s) (hτ : 0<τ)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] [NeZero (modulusCard Q)]
    (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ≠1) :
    let m := modulusCard Q
    let P := Real.log (r^2)
    let T := inverseBound r s
    let A := embeddingCLM r s
    let J := ⌈shape P T A+2⌉₊
    ‖finiteGridHeat r s τ Q ψ‖ ≤ (m:ℝ)^2 *
      (6*(2*(J:ℝ)+1)^2 + 8*envelopeConstant P T A*Real.log (1+(gaussianScale P T τ m)⁻¹)) := by
  let m := modulusCard Q
  let R := ZMod m × ZMod m
  let P := Real.log (r^2)
  let T := inverseBound r s
  let A := embeddingCLM r s
  let J := ⌈shape P T A+2⌉₊
  let V := (∫ x, heatWeight P τ (A x))/(m:ℝ)^2
  let E := 6*(2*(J:ℝ)+1)^2 + 8*envelopeConstant P T A*Real.log (1+(gaussianScale P T τ m)⁻¹)
  let c := fun p : R ↦ ψ (Ideal.Quotient.mk Q (⟨p.1.val,p.2.val⟩ : GI))
  let W := fun p : R ↦ residueHeat r s τ m p
  have hc : ∑ p : R, c p=0 := grid_residue_sum_zero Q ψ hψ
  have hm : (0:ℝ)<(m:ℝ) := by exact_mod_cast (Nat.card_pos : 0<Nat.card (GI ⧸ Q))
  have hE (p : R) : ‖W p-V‖≤E := by
    have ha₁ : (p.1.val:ℝ) ∈ Icc 0 (m:ℝ) := ⟨by positivity,by exact_mod_cast (ZMod.val_lt p.1).le⟩
    have ha₂ : (p.2.val:ℝ) ∈ Icc 0 (m:ℝ) := ⟨by positivity,by exact_mod_cast (ZMod.val_lt p.2).le⟩
    exact (golden_heat_quadrature hr hrs hτ hm ha₁ ha₂).2
  have hsub : (∑ p : R, c p*(W p:ℂ)) = ∑ p : R, c p*((W p:ℂ)-(V:ℂ)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,←Finset.sum_mul,hc,zero_mul,sub_zero]
  change ‖∑ p : R, c p*(W p:ℂ)‖ ≤ (m:ℝ)^2*E
  rw [hsub]
  calc
    _ ≤ ∑ p : R, ‖c p*((W p:ℂ)-(V:ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _p : R, E := by
      apply Finset.sum_le_sum
      intro p _
      rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real]
      simpa only [one_mul] using mul_le_mul (mulChar_norm_le ψ _) (hE p) (norm_nonneg _) zero_le_one
    _ = _ := by
      simp [R,nsmul_eq_mul,Fintype.card_prod,ZMod.card,pow_two]

end RootTwoDot.HinzMitsuiHeatResidues

end

section
namespace RootTwoDot.HinzMitsuiHeatResidueReindex
open HinzVaughan HinzMitsuiGridResidue HinzMitsuiHeatTiling



noncomputable def integerResidueEquiv (m : ℕ) [NeZero m] : ℤ ≃ ZMod m × ℤ where
  toFun z := ((z:ZMod m), z/(m:ℤ))
  invFun p := (p.1.val:ℤ)+(m:ℤ)*p.2
  left_inv z := by
    change ((z:ZMod m).val:ℤ)+(m:ℤ)*(z/(m:ℤ))=z
    rw [ZMod.val_intCast,Int.emod_add_mul_ediv]
  right_inv p := by
    have hm : (0:ℤ)<(m:ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne m))
    apply Prod.ext
    · change (((p.1.val:ℤ)+(m:ℤ)*p.2 : ℤ) : ZMod m) = p.1
      simp
    · change ((p.1.val:ℤ)+(m:ℤ)*p.2)/(m:ℤ)=p.2
      rw [Int.add_mul_ediv_left _ _ hm.ne']
      have h₁ : (0:ℤ)≤(p.1.val:ℤ) := by positivity
      have h₂ : (p.1.val:ℤ) < |(m:ℤ)| := by
        rw [abs_of_nonneg hm.le]
        exact_mod_cast ZMod.val_lt p.1
      rw [Int.ediv_eq_zero_of_lt_abs h₁ h₂,zero_add]

noncomputable def latticeResidueEquiv (m : ℕ) [NeZero m] :
    (ℤ×ℤ) ≃ (ZMod m × ZMod m) × (ℤ×ℤ) :=
  ((integerResidueEquiv m).prodCongr (integerResidueEquiv m)).trans
    (Equiv.prodProdProdComm (ZMod m) ℤ (ZMod m) ℤ)

theorem latticeResidueEquiv_symm_apply (m : ℕ) [NeZero m]
    (p : ZMod m × ZMod m) (n : ℤ×ℤ) :
    (latticeResidueEquiv m).symm (p,n)=
      ((p.1.val:ℤ)+(m:ℤ)*n.1,(p.2.val:ℤ)+(m:ℤ)*n.2) := rfl

theorem latticeResidueEquiv_center (m : ℕ) [NeZero m]
    (p : ZMod m × ZMod m) (n : ℤ×ℤ) :
    let z := (latticeResidueEquiv m).symm (p,n)
    ((z.1:ℝ),(z.2:ℝ))=center m (p.1.val,p.2.val) n := by
  dsimp only
  rw [latticeResidueEquiv_symm_apply]
  simp [center]


theorem latticeResidueEquiv_quotient (Q : Ideal GI) [Finite (GI ⧸ Q)] [NeZero (modulusCard Q)]
    (p : ZMod (modulusCard Q) × ZMod (modulusCard Q)) (n : ℤ×ℤ) :
    let z := (latticeResidueEquiv (modulusCard Q)).symm (p,n)
    Ideal.Quotient.mk Q (⟨z.1,z.2⟩ : GI)=Ideal.Quotient.mk Q (⟨p.1.val,p.2.val⟩ : GI) := by
  dsimp only
  rw [latticeResidueEquiv_symm_apply, ←gridQuotient_int, ←gridQuotient_val]
  simp

end RootTwoDot.HinzMitsuiHeatResidueReindex

end

section
namespace RootTwoDot.HinzMitsuiHeatLattice

open Set HinzVaughan HinzMitsuiGridResidue HinzMitsuiHeatTiling HinzMitsuiHeatWeight
  HinzMitsuiHeatGoldenCell HinzMitsuiHeatGlobalQuadrature HinzMitsuiHeatResidues
  HinzMitsuiHeatResidueReindex
open scoped BigOperators Classical

noncomputable def latticeTerm (r s τ : ℝ) (Q : Ideal GI) (ψ : MulChar (GI ⧸ Q) ℂ)
    (z : ℤ×ℤ) : ℂ :=
  ψ (Ideal.Quotient.mk Q (⟨z.1,z.2⟩ : GI)) *
    (heatWeight (Real.log (r^2)) τ (embeddingCLM r s ((z.1:ℝ),(z.2:ℝ))):ℂ)

private theorem heat_nonneg (P τ : ℝ) (x : ℝ×ℝ) : 0≤heatWeight P τ x := by
  unfold heatWeight HinzMitsuiSmoothAngle.angularBump
  split <;> positivity



theorem lattice_hasSum {r s τ : ℝ} (hr : 1<r) (hrs : r≠s) (hτ : 0<τ)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] [NeZero (modulusCard Q)] (ψ : MulChar (GI ⧸ Q) ℂ) :
    HasSum (latticeTerm r s τ Q ψ) (finiteGridHeat r s τ Q ψ) := by
  let m := modulusCard Q
  let R := ZMod m × ZMod m
  let e := (latticeResidueEquiv m).symm
  let c := fun p : R ↦ ψ (Ideal.Quotient.mk Q (⟨p.1.val,p.2.val⟩ : GI))
  let w := fun p : R ↦ fun n : ℤ×ℤ ↦
    heatWeight (Real.log (r^2)) τ (embeddingCLM r s (center m (p.1.val,p.2.val) n))
  let f := fun z : R × (ℤ×ℤ) ↦ c z.1*(w z.1 z.2:ℂ)
  have he (z : R × (ℤ×ℤ)) : latticeTerm r s τ Q ψ (e z) = f z := by
    rcases z with ⟨p,n⟩
    exact congrArg₂ (· * ·) (congrArg ψ (latticeResidueEquiv_quotient Q p n))
      (congrArg (fun v ↦ (heatWeight (Real.log (r^2)) τ (embeddingCLM r s v):ℂ))
        (latticeResidueEquiv_center m p n))
  have hm : (0:ℝ)<(m:ℝ) := by exact_mod_cast (Nat.card_pos : 0<Nat.card (GI ⧸ Q))
  have hw (p : R) : Summable (w p) := by
    have ha₁ : (p.1.val:ℝ)∈Icc 0 (m:ℝ) := ⟨by positivity,by exact_mod_cast (ZMod.val_lt p.1).le⟩
    have ha₂ : (p.2.val:ℝ)∈Icc 0 (m:ℝ) := ⟨by positivity,by exact_mod_cast (ZMod.val_lt p.2).le⟩
    exact (golden_heat_quadrature hr hrs hτ hm ha₁ ha₂).1
  have hnorm : Summable fun z : R × (ℤ×ℤ) ↦ ‖f z‖ := by
    refine (summable_prod_of_nonneg (fun z ↦ norm_nonneg (f z))).mpr
      ⟨fun p ↦ ?_,(hasSum_fintype _).summable⟩
    apply ((hw p).mul_left ‖c p‖).congr
    intro n
    change ‖c p‖*w p n = ‖c p*(w p n:ℂ)‖
    rw [norm_mul, Complex.norm_real,Real.norm_of_nonneg (heat_nonneg ..)]
  have hf : Summable f := hnorm.of_norm
  have hrows (p : R) : Summable fun n ↦ f (p,n) :=
    (Complex.summable_ofReal.mpr (hw p)).mul_left (c p)
  have htsum : (∑' z, f z) = finiteGridHeat r s τ Q ψ := by
    rw [hf.tsum_prod' hrows,tsum_fintype]
    apply Finset.sum_congr rfl
    intro p _
    change (∑' n, c p*(w p n:ℂ))=c p*(residueHeat r s τ m p:ℂ)
    rw [tsum_mul_left,←Complex.ofReal_tsum]
    rfl
  apply e.hasSum_iff.mp
  change HasSum (fun z ↦ latticeTerm r s τ Q ψ (e z)) _
  rw [show (fun z ↦ latticeTerm r s τ Q ψ (e z))=f from funext he]
  exact htsum ▸ hf.hasSum

end RootTwoDot.HinzMitsuiHeatLattice

end

section
namespace RootTwoDot.HinzMitsuiSiegelTaylor
open HinzVaughan HinzMitsuiAngle HinzMitsuiShifted HinzGoldenEuler
open scoped Classical

theorem twistedIdeal_zero_product {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {I J : Ideal GI} (χ : MulChar (GI⧸I) ℂ) (ψ : MulChar (GI⧸J) ℂ) (A : Ideal GI) :
    twistedIdeal ht hn hr (commonProductChar χ ψ) 0 A=
      twistedIdeal ht hn hr χ 0 A*twistedIdeal ht hn hr ψ 0 A := by
  by_cases h : A=⊥
  · simp [twistedIdeal,h]
  · simp [twistedIdeal,h,twistedValue,wave,commonProductChar_apply]

end RootTwoDot.HinzMitsuiSiegelTaylor

end

section
namespace RootTwoDot.HinzMitsuiSmoothAngle
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes HinzMitsuiShifted
open scoped Classical BigOperators
open Set

theorem smoothing_support_exact {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {a b : GI} (ha : 0<σ r a ∧ 0<σ s a) (hb : 0<σ r b ∧ 0<σ s b)
    (hA : rawAngle r s a ∈ Ico 0 1) (he : prin a=prin b)
    (hs : angularBump (rawAngle r s b)≠0) :
    b=a ∨ b=a*(↑(periodUnit⁻¹) : GI) := by
  obtain ⟨j,hj,hangle⟩ := positive_generators_related ht hn hr ha hb he
  have hh := abs_lt.mp (angularBump_nonzero_iff.mp hs)
  have hlow : (-2:ℝ)<j := by linarith [hA.2,hh.1]
  have hhi : (j:ℝ)<1 := by linarith [hA.1,hh.2]
  have hlz : (-2:ℤ)<j := by exact_mod_cast hlow
  have hhz : j<1 := by exact_mod_cast hhi
  have hj' : j=0 ∨ j= -1 := by omega
  rcases hj' with rfl | rfl
  · exact Or.inl (by simpa using hj)
  · exact Or.inr (by simpa using hj)

theorem zero_mode_smooth_two_lifts {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ)
    (hperiod : ψ (Ideal.Quotient.mk Q (periodUnit:GI))=1)
    {a : GI} {J : Ideal GI} (ha : 0<σ r a ∧ 0<σ s a) (hJ : prin a=J)
    (hA : rawAngle r s a∈Ico 0 1) :
    let b : GI := a*↑(periodUnit⁻¹)
    (angularBump (rawAngle r s a):ℂ)*ψ (Ideal.Quotient.mk Q a)+
      (angularBump (rawAngle r s b):ℂ)*ψ (Ideal.Quotient.mk Q b)
        = twistedIdeal ht hn hr ψ 0 J := by
  dsimp only
  let b : GI := a*↑(periodUnit⁻¹)
  have hbJ : prin b=J := by
    rw [←hJ]
    apply Ideal.span_singleton_eq_span_singleton.mpr
    exact ⟨periodUnit,by simp [b,mul_assoc]⟩
  have hb : 0<σ r b ∧ 0<σ s b := by
    simpa [b] using mul_pos_both ht hn ha (period_power_pos ht hn (-1))
  have hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave 0 1=1 := by simp [hperiod,wave]
  have hval (c : GI) (hc : 0<σ r c ∧ 0<σ s c) (hcJ : prin c=J) :
      ψ (Ideal.Quotient.mk Q c)=twistedIdeal ht hn hr ψ 0 J := by
    rw [twistedIdeal_generator ht hn hr ψ hp hc hcJ]
    simp [twistedValue,wave]
  have hθ : rawAngle r s b=rawAngle r s a-1 := by
    simpa [b,sub_eq_add_neg] using rawAngle_translate ht hn hr ha (-1)
  change (angularBump (rawAngle r s a):ℂ)*ψ (Ideal.Quotient.mk Q a)+
    (angularBump (rawAngle r s b):ℂ)*ψ (Ideal.Quotient.mk Q b)=_
  rw [hval a ha hJ,hval b hb hbJ,hθ,←add_mul,←Complex.ofReal_add,
    angularBump_partition (Ico_subset_Icc_self hA),Complex.ofReal_one,one_mul]

end RootTwoDot.HinzMitsuiSmoothAngle

end

section
namespace RootTwoDot.HinzMitsuiHeatIdeal
open Set GoldenTypeI HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes HinzMitsuiShifted
  HinzMitsuiSmoothAngle HinzMitsuiHeatWeight HinzMitsuiHeatGoldenCell HinzMitsuiHeatLattice
  HinzMitsuiHeatResidues HinzMitsuiGridResidue HinzMitsuiNormGrouping HinzMitsuiFiniteContinuation
open scoped Classical BigOperators

noncomputable def elementHeat (r s τ : ℝ) (Q : Ideal GI) (ψ : MulChar (GI ⧸ Q) ℂ) (a : GI) : ℂ :=
  latticeTerm r s τ Q ψ (a.re,a.im)

noncomputable def idealHeatTerm {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (τ : ℝ) {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ) (J : Ideal GI) : ℂ :=
  (Real.exp (-τ*normI J):ℂ)*twistedIdeal ht hn hr ψ 0 J

private theorem elementHeat_pos {r s τ : ℝ} (ht : r+s=2) (hn : r*s= -1) {Q : Ideal GI}
    (ψ : MulChar (GI ⧸ Q) ℂ) {a : GI} (ha : 0<σ r a ∧ 0<σ s a) :
    elementHeat r s τ Q ψ a =
      (Real.exp (-τ*normI (prin a)):ℂ) *
        ((angularBump (rawAngle r s a):ℂ)*ψ (Ideal.Quotient.mk Q a)) := by
  change ψ (Ideal.Quotient.mk Q a) *
    (heatWeight (Real.log (r^2)) τ (embeddingCLM r s ((a.re:ℝ),(a.im:ℝ))):ℂ) = _
  rw [embeddingCLM_integral,heatWeight_embeddings ha,←norm_prin ht hn ha.1.le ha.2.le,Complex.ofReal_mul]
  ring

private theorem elementHeat_zero_off {r s τ : ℝ} {Q : Ideal GI}
    (ψ : MulChar (GI ⧸ Q) ℂ) {a : GI} (ha : ¬ (0<σ r a ∧ 0<σ s a)) :
    elementHeat r s τ Q ψ a=0 := by
  change ψ (Ideal.Quotient.mk Q a) *
    (heatWeight (Real.log (r^2)) τ (embeddingCLM r s ((a.re:ℝ),(a.im:ℝ))):ℂ) = _
  rw [embeddingCLM_integral]
  simp [heatWeight,ha]




theorem ideal_fiber_hasSum {r s τ : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) {Q : Ideal GI}
    (ψ : MulChar (GI ⧸ Q) ℂ) (hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))=1) (J : Ideal GI) :
    HasSum (fun a : {a : GI // prin a=J} ↦ elementHeat r s τ Q ψ a)
      (idealHeatTerm ht hn hr τ ψ J) := by
  by_cases hJ : J=⊥
  · subst J
    have hzero (a : {a : GI // prin a=⊥}) : elementHeat r s τ Q ψ a=0 := by
      apply elementHeat_zero_off ψ
      rw [Ideal.span_singleton_eq_bot.mp a.property]
      simp [σ,QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero]
    simp [hzero,idealHeatTerm,twistedIdeal]
  · let a := canonicalGenerator ht hn hr J hJ
    let b : GI := a*↑(periodUnit⁻¹)
    obtain ⟨haJ,ha,haθ⟩ := canonical_spec ht hn hr J hJ
    change prin a=J at haJ
    change 0<σ r a ∧ 0<σ s a at ha
    change rawAngle r s a∈Ico 0 1 at haθ
    have hb : 0<σ r b ∧ 0<σ s b := by
      simpa [b] using mul_pos_both ht hn ha (period_power_pos ht hn (-1))
    have hbJ : prin b=J := by
      rw [←haJ]
      exact Ideal.span_singleton_eq_span_singleton.mpr ⟨periodUnit,by simp [b,mul_assoc]⟩
    have hθ : rawAngle r s b=rawAngle r s a-1 := by
      simpa [b,sub_eq_add_neg] using rawAngle_translate ht hn hr ha (-1)
    let a' : {a : GI // prin a=J} := ⟨a,haJ⟩
    let b' : {a : GI // prin a=J} := ⟨b,hbJ⟩
    have hab : a'≠b' := by
      intro he
      have he' : a=b := congrArg Subtype.val he
      rw [←he'] at hθ
      linarith
    have hzero (z : {a : GI // prin a=J})
        (hz : z∉({a',b'} : Finset {a : GI // prin a=J})) :
        elementHeat r s τ Q ψ z=0 := by
      by_cases hzpos : 0<σ r z ∧ 0<σ s z
      · by_cases hzb : angularBump (rawAngle r s z)=0
        · rw [elementHeat_pos ht hn ψ hzpos,hzb,Complex.ofReal_zero,zero_mul,mul_zero]
        · have hh := smoothing_support_exact ht hn hr ha hzpos haθ (haJ.trans z.property.symm) hzb
          rcases hh with hh | hh
          · have he : z=a' := Subtype.ext hh
            exact False.elim (hz (he ▸ Finset.mem_insert_self _ _))
          · exact False.elim (hz (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext hh))))
      · exact elementHeat_zero_off ψ hzpos
    have hsum : HasSum (fun z : {a : GI // prin a=J} ↦ elementHeat r s τ Q ψ z)
        (∑ z ∈ ({a',b'} : Finset {a : GI // prin a=J}), elementHeat r s τ Q ψ z) :=
      hasSum_sum_of_ne_finset_zero hzero
    have hval : (∑ z ∈ ({a',b'} : Finset {a : GI // prin a=J}), elementHeat r s τ Q ψ z)
        = idealHeatTerm ht hn hr τ ψ J := by
      rw [Finset.sum_pair hab]
      change elementHeat r s τ Q ψ a+elementHeat r s τ Q ψ b=_
      rw [elementHeat_pos ht hn ψ ha,elementHeat_pos ht hn ψ hb,haJ,hbJ,←mul_add]
      have hh := zero_mode_smooth_two_lifts ht hn hr ψ hp ha haJ haθ
      exact congrArg ((Real.exp (-τ*normI J):ℂ)*·) hh
    exact hval ▸ hsum

private def coordinatesEquiv : GI ≃ ℤ×ℤ where
  toFun a := (a.re,a.im)
  invFun z := ⟨z.1,z.2⟩
  left_inv := by intro a; cases a; rfl
  right_inv := by intro z; cases z; rfl



theorem ideal_heat_hasSum {r s τ : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hτ : 0<τ)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] [NeZero (modulusCard Q)] (ψ : MulChar (GI ⧸ Q) ℂ)
    (hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))=1) :
    HasSum (idealHeatTerm ht hn hr τ ψ) (finiteGridHeat r s τ Q ψ) := by
  have hrs : r≠s := by intro hh; rw [←hh] at ht; linarith
  have hE : HasSum (elementHeat r s τ Q ψ) (finiteGridHeat r s τ Q ψ) :=
    coordinatesEquiv.hasSum_iff.mpr (lattice_hasSum hr hrs hτ Q ψ)
  exact ((Equiv.sigmaFiberEquiv prin).hasSum_iff.mpr hE).sigma
    (fun J ↦ ideal_fiber_hasSum ht hn hr ψ hp J)

end RootTwoDot.HinzMitsuiHeatIdeal

end
