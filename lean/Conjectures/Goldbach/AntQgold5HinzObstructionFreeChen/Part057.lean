import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part015
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part056
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.Analysis.Normed.Algebra.Exponential
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part050
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part051

section
namespace GoldbachDot.HinzPrincipalHeatScaling
open MeasureTheory
open HinzMitsuiHeatWeight HinzMitsuiHeatScalars HinzMitsuiHeatGoldenCell HinzMitsuiHeatGlobalQuadrature
open scoped MeasureTheory Topology
open Filter Asymptotics
open HinzMitsuiHeatDecay HinzMitsuiHeatNormGrouping HinzMitsuiFiniteContinuation HinzMitsuiNormGrouping

noncomputable def heatMass (r s τ : ℝ) : ℝ :=
  ∫ x : ℝ×ℝ, heatWeight (Real.log (r^2)) τ (embeddingCLM r s x)

 
theorem heatMass_scaling {r s τ : ℝ} (hτ : 0<τ) :
    heatMass r s τ = τ⁻¹*heatMass r s 1 := by
  let f (x : ℝ×ℝ) := heatWeight (Real.log (r^2)) 1 (embeddingCLM r s x)
  let d := Real.sqrt τ
  have hd : 0≤d := Real.sqrt_nonneg _
  have hds : d^2=τ := Real.sq_sqrt hτ.le
  have he (x : ℝ×ℝ) : f (d • x) = heatWeight (Real.log (r^2)) τ (embeddingCLM r s x) := by
    unfold f
    rw [map_smul,heatWeight_scale _ _ (Real.sqrt_pos.mpr hτ),one_mul,hds]
  unfold heatMass
  simp_rw [←he]
  change (∫ x : ℝ×ℝ, f (d • x)) = τ⁻¹*∫ x : ℝ×ℝ, f x
  rw [Measure.integral_comp_smul_of_nonneg volume f d (hR := hd)]
  simp [Module.finrank_prod,hds,smul_eq_mul]

open HinzVaughan HinzMitsuiShifted HinzMitsuiHeatIdeal HinzMitsuiHeatResidues
open HinzMitsuiHeatLattice HinzMitsuiHeatTiling HinzMitsuiGridResidue
open HinzMitsuiHeatRemoteEnvelope Set

theorem quotient_top_one (a : GI) : Ideal.Quotient.mk (⊤ : Ideal GI) a=1 := by
  rw [←map_one (Ideal.Quotient.mk (⊤ : Ideal GI))]
  exact Ideal.Quotient.eq.mpr (by simp)

private instance : Subsingleton (GI ⧸ (⊤ : Ideal GI)) := ⟨fun a b => by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [quotient_top_one,quotient_top_one]⟩

private instance : NeZero (modulusCard (⊤ : Ideal GI)) :=
  ⟨by rw [show modulusCard (⊤ : Ideal GI)=1 from Nat.card_unique]; decide⟩

noncomputable def principalHeat (τ : ℝ) : ℂ :=
  ∑' J : Ideal GI, if J=⊥ then 0 else (Real.exp (-τ*normI J):ℂ)

 
theorem principalHeat_lattice {r s τ : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hτ : 0<τ) :
    principalHeat τ =
      ((∑' z : ℤ×ℤ,heatWeight (Real.log (r^2)) τ
         (embeddingCLM r s ((z.1:ℝ),(z.2:ℝ)))):ℂ) := by
  let Q : Ideal GI := ⊤
  let ψ : MulChar (GI ⧸ Q) ℂ := 1
  have hchar (a : GI) : ψ (Ideal.Quotient.mk Q a)=1 := by
    rw [show Ideal.Quotient.mk Q a=1 from quotient_top_one a,map_one]
  have hrs : r≠s := by intro h; rw [←h] at ht; linarith
  have hi := ideal_heat_hasSum ht hn hr hτ Q ψ (hchar _)
  have hl := lattice_hasSum hr hrs hτ Q ψ
  have hie (J : Ideal GI) : idealHeatTerm ht hn hr τ ψ J =
      if J=⊥ then 0 else (Real.exp (-τ*normI J):ℂ) := by
    by_cases he : J=⊥
    · simp [idealHeatTerm,twistedIdeal,he]
    · simp [idealHeatTerm,twistedIdeal,he,twistedValue,wave,hchar]
  have hle (z : ℤ×ℤ) : latticeTerm r s τ Q ψ z =
      (heatWeight (Real.log (r^2)) τ (embeddingCLM r s ((z.1:ℝ),(z.2:ℝ))):ℂ) := by
    simp [latticeTerm,hchar]
  have H := hi.tsum_eq.trans hl.tsum_eq.symm
  simpa only [hie,hle,←Complex.ofReal_tsum,principalHeat] using H

 

theorem principalHeat_bound {r s τ : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hτ : 0<τ) :
    let P := Real.log (r^2)
    let T := inverseBound r s
    let A := embeddingCLM r s
    let J := ⌈shape P T A+2⌉₊
    ‖principalHeat τ-(τ⁻¹*heatMass r s 1:ℝ)‖ ≤
      6*(2*(J:ℝ)+1)^2 + 8*envelopeConstant P T A*Real.log (1+(gaussianScale P T τ 1)⁻¹) := by
  have hrs : r≠s := by intro h; rw [←h] at ht; linarith
  have ha₁ : ((0:ℝ×ℝ).1)∈Icc (0:ℝ) 1 := by norm_num
  have ha₂ : ((0:ℝ×ℝ).2)∈Icc (0:ℝ) 1 := by norm_num
  have H := (golden_heat_quadrature hr hrs hτ (show (0:ℝ)<1 by norm_num) ha₁ ha₂).2
  rw [principalHeat_lattice ht hn hr hτ,←heatMass_scaling hτ,←Complex.ofReal_tsum,←Complex.ofReal_sub,Complex.norm_real]
  simpa [HinzMitsuiHeatTiling.center,heatMass] using H

 

theorem principal_coeff_eq {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    twistedCoeff ht hn hr (1 : MulChar (GI ⧸ (⊤ : Ideal GI)) ℂ) 0 =
      angularCoeff ht hn hr 0 := by
  funext n
  unfold twistedCoeff angularCoeff
  refine Finset.sum_congr rfl (fun J hJ => ?_)
  have he := (mem_normFiber.mp hJ).1
  rw [HinzGoldenEulerBoundary.mode_zero ht hn hr he, twistedIdeal, dite_eq_left he,twistedValue,
    quotient_top_one,map_one,wave]
  simp

theorem principal_norm_heat {r s τ : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hτ : 0<τ) : HasSum (normHeatTerm (angularCoeff ht hn hr 0) τ) (principalHeat τ) := by
  let Q : Ideal GI := ⊤
  let ψ : MulChar (GI ⧸ Q) ℂ := 1
  have hp (a : GI) : ψ (Ideal.Quotient.mk Q a)=1 := by
    rw [show Ideal.Quotient.mk Q a=1 from quotient_top_one a,map_one]
  have h := norm_heat_hasSum ht hn hr hτ Q ψ (hp _)
  have hi := ideal_heat_hasSum ht hn hr hτ Q ψ (hp _)
  have hi' : finiteGridHeat r s τ Q ψ = principalHeat τ := by
    rw [←hi.tsum_eq]
    unfold principalHeat
    congr 1
    funext J
    by_cases he : J=⊥
    · simp [idealHeatTerm,twistedIdeal,he]
    · simp [idealHeatTerm,twistedIdeal,he,twistedValue,wave,hp]
  rw [hi'] at h
  exact principal_coeff_eq ht hn hr ▸ h

private theorem log_inv_scale {τ k b : ℝ} (hτ : 0<τ) (hτ₁ : τ≤1) (hk : 0≤k) (hb : 0<b) :
    Real.log (1+k/τ) ≤ (Real.log (1+k)+b⁻¹)*τ^(-b) := by
  have hs : 0≤ -Real.log τ := neg_nonneg.mpr (Real.log_nonpos hτ.le hτ₁)
  have hpow : τ^(-b)=Real.exp (b*(-Real.log τ)) := by
    rw [Real.rpow_def_of_pos hτ]
    congr 1
    ring
  have hpow₁ : 1≤τ^(-b) := by
    rw [hpow]
    exact Real.one_le_exp_iff.mpr (mul_nonneg hb.le hs)
  have hlog : -Real.log τ≤b⁻¹*τ^(-b) := by
    have he := Real.add_one_le_exp (b*(-Real.log τ))
    rw [hpow,←div_eq_inv_mul,le_div_iff₀ hb]
    linarith only [he]
  have hf : 1+k/τ≤(1+k)/τ := by
    apply (le_div_iff₀ hτ).mpr
    calc
      _ = τ+k := by field_simp
      _ ≤ _ := by linarith
  calc
    _ ≤ Real.log ((1+k)/τ) := Real.log_le_log (by positivity) hf
    _ = Real.log (1+k)-Real.log τ := Real.log_div (by positivity) hτ.ne'
    _ ≤ Real.log (1+k)*τ^(-b)+b⁻¹*τ^(-b) := by
      have hh := mul_le_mul_of_nonneg_left hpow₁ (Real.log_nonneg (by linarith : 1≤1+k))
      linarith
    _ = _ := by ring

theorem principal_heat_sub_pole_small {r s b : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hb : 0<b) :
    (fun τ : ℝ => principalHeat τ-(τ⁻¹*heatMass r s 1:ℝ)) =O[𝓝[>] (0:ℝ)] (· ^(-b)) := by
  let P := Real.log (r^2)
  let T := inverseBound r s
  let A := embeddingCLM r s
  let J := ⌈shape P T A+2⌉₊
  let B := 6*(2*(J:ℝ)+1)^2
  let C := 8*envelopeConstant P T A
  let k := 2*(distanceScale P T)^2
  have hT : 0<T := inverseBound_pos _ _
  have hC : 0≤C := mul_nonneg (by norm_num) (envelopeConstant_nonneg P hT.le A)
  have hB : 0≤B := by dsimp [B]; positivity
  have hk : 0≤k := by dsimp [k]; positivity
  refine IsBigO.of_bound (B+C*(Real.log (1+k)+b⁻¹)) ?_
  have ht₀ : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have ht₁ : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t≤1 :=
    nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [ht₀,ht₁] with τ hτ hτ₁
  have hd : 0<distanceScale P T := by unfold distanceScale; positivity
  have hpow : 1≤τ^(-b) := by
    rw [Real.rpow_def_of_pos hτ]
    exact Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (Real.log_nonpos hτ.le hτ₁) (neg_nonpos.mpr hb.le))
  have h := principalHeat_bound ht hn hr hτ
  change ‖principalHeat τ-(τ⁻¹*heatMass r s 1:ℝ)‖≤B+C*Real.log (1+(gaussianScale P T τ 1)⁻¹) at h
  rw [show (gaussianScale P T τ 1)⁻¹=k/τ by dsimp [k,gaussianScale]; field_simp] at h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hτ.le _)]
  refine h.trans ?_
  calc
    _ ≤ B*τ^(-b)+C*((Real.log (1+k)+b⁻¹)*τ^(-b)) :=
      ( add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hB))
        (mul_le_mul_of_nonneg_left (log_inv_scale hτ hτ₁ hk hb) hC)
    _ = _ := by ring

end GoldbachDot.HinzPrincipalHeatScaling

end

section
namespace GoldbachDot.HinzMitsuiHeatPrincipalMellin
open Set Filter Asymptotics MeasureTheory HinzVaughan HinzMitsuiAngle
  HinzMitsuiHeatDecay HinzMitsuiHeatPole HinzPrincipalHeatScaling HinzMitsuiNormGrouping
  HinzMitsuiFiniteContinuation HinzMitsuiHeatNormGrouping HinzMitsuiHeatContinuation
open scoped Topology

noncomputable def regularizedPrincipal {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) : ℂ→ℂ :=
  poleCleared (normHeat (angularCoeff ht hn hr 0)) (heatMass r s 1)

theorem principal_coeff_zero {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    angularCoeff ht hn hr 0 0=0 := by
  rw [←principal_coeff_eq ht hn hr]
  exact zero_twistedCoeff ht hn hr _

theorem principal_coeff_summable {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {z : ℂ} (hz : 1<z.re) : LSeriesSummable (angularCoeff ht hn hr 0) z := by
  rw [←principal_coeff_eq ht hn hr]
  exact twistedCoeff_summable ht hn hr _ 0 hz

private theorem principal_mellin_inputs {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    let H := normHeat (angularCoeff ht hn hr 0)
    let ρ : ℂ := heatMass r s 1
    LocallyIntegrableOn H (Ioi 0) ∧
      (H =O[atTop] (fun t : ℝ ↦ Real.exp (-(1/2:ℝ)*t))) ∧
      ∀ (b : ℝ), 0<b → (fun t : ℝ ↦ H t-ρ/(t:ℂ)) =O[𝓝[>] (0:ℝ)] (· ^(-b)) := by
  let c := angularCoeff ht hn hr 0
  have hu (τ : ℝ) (hτ : 0<τ) : Summable (normHeatTerm c τ) :=
    (principal_norm_heat ht hn hr hτ).summable
  refine ⟨(normHeat_continuousOn hu).locallyIntegrableOn measurableSet_Ioi,
    normHeat_exponential (principal_coeff_zero ht hn hr) (hu (1/2) (by norm_num)),?_⟩
  intro b hb
  apply (principal_heat_sub_pole_small ht hn hr hb).congr' _ EventuallyEq.rfl
  have he : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t ∈ Ioi 0 := self_mem_nhdsWithin
  filter_upwards [he] with t ht'
  have hval : normHeat c t=principalHeat t := (principal_norm_heat ht hn hr ht').tsum_eq
  rw [hval,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

theorem regularizedPrincipal_holomorphic {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    DifferentiableOn ℂ (regularizedPrincipal ht hn hr) {z : ℂ | 0<z.re} := by
  obtain ⟨hco,hl,hs⟩ := principal_mellin_inputs ht hn hr
  exact poleCleared_holomorphic (by norm_num : 0<(1/2:ℝ)) hco hl hs

theorem regularizedPrincipal_agrees {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {z : ℂ} (hz : 1<z.re) : regularizedPrincipal ht hn hr z =
      (z-1)*LSeries (angularCoeff ht hn hr 0) z := by
  obtain ⟨hco,hl,hs⟩ := principal_mellin_inputs ht hn hr
  have hb : 0<z.re/2 := by linarith
  have hres := mellinConvergent_of_isBigO_rpow_exp (by norm_num : 0<(1/2:ℝ))
    (hco.sub (heatPole_locallyIntegrable (heatMass r s 1)))
    (heatResidual_large hl) (heatResidual_small (hs _ hb)) (s:=z) (by linarith)
  exact poleCleared_agrees_LSeries (principal_coeff_zero ht hn hr) _ hz
    (principal_coeff_summable ht hn hr hz) hres

 


theorem holomorphic_product_if_zero {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] [NeZero (HinzMitsuiGridResidue.modulusCard Q)]
    (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ≠1) (hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))=1)
    (hzero : mellinContinuation (twistedCoeff ht hn hr ψ 0) 1=0) :
    ∃ F : ℂ→ℂ, DifferentiableOn ℂ F {z : ℂ | 0<z.re} ∧
      ∀ z : ℂ, 1<z.re → F z=
        LSeries (angularCoeff ht hn hr 0) z*LSeries (twistedCoeff ht hn hr ψ 0) z := by
  let G := fun z ↦ regularizedPrincipal ht hn hr z * mellinContinuation (twistedCoeff ht hn hr ψ 0) z
  have hG : DifferentiableOn ℂ G {z : ℂ | 0<z.re} :=
    (regularizedPrincipal_holomorphic ht hn hr).mul
      (zero_frequency_mellin_holomorphic ht hn hr Q ψ hψ hp)
  have hOpen : IsOpen {z : ℂ | 0<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (1:ℂ)∈{z : ℂ | 0<z.re} := by simp
  refine ⟨dslope G 1,(Complex.differentiableOn_dslope (hOpen.mem_nhds hmem)).mpr hG,?_⟩
  intro z hz
  have hne : z≠1 := by rintro rfl; simp at hz
  rw [dslope_of_ne G hne,slope_def_field]
  unfold G
  rw [hzero,mul_zero,sub_zero,regularizedPrincipal_agrees ht hn hr hz,
    zero_frequency_mellin_agrees ht hn hr ψ hz]
  field_simp [sub_ne_zero.mpr hne]

end GoldbachDot.HinzMitsuiHeatPrincipalMellin

end

section
namespace GoldbachDot.HinzMitsuiLandauLocal
open Complex LSeries Set Filter
open scoped ComplexOrder BigOperators

set_option maxHeartbeats 1400000 in
lemma log_iterate_apply (a : ℕ→ℂ) (m n : ℕ) :
    (logMul^[m] a) n = (Complex.log n)^m * a n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    simp only [logMul,ih]
    ring

set_option maxHeartbeats 1400000 in
lemma log_iterate_term (a : ℕ→ℂ) (m n : ℕ) (s : ℂ) :
    LSeries.term (logMul^[m] a) s n =
      (Complex.log n)^m * LSeries.term a s n := by
  by_cases hn : n=0
  · subst n; simp
  · rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,log_iterate_apply,mul_div_assoc]

set_option maxHeartbeats 1400000 in
private noncomputable def baseTerm (a : ℕ→ℂ) (n : ℕ) : ℝ := (LSeries.term a (2:ℂ) n).re

set_option maxHeartbeats 1400000 in
private noncomputable def rowTerm (a : ℕ→ℂ) (y : ℝ) (m n : ℕ) : ℝ :=
  ((2-y)*Real.log (n:ℝ))^m/(m.factorial:ℝ)*baseTerm a n

set_option maxHeartbeats 1400000 in
private theorem row_hasSum (a : ℕ→ℂ) (F : ℂ→ℂ) (y : ℝ)
    (hc : abscissaOfAbsConv a < (2:ℂ).re)
    (hEq : ∀ z : ℂ,1<z.re → F z=LSeries a z) (m : ℕ) :
    HasSum (rowTerm a y m)
      ((((m.factorial:ℂ)⁻¹ • ((y:ℂ)-2)^m • iteratedDeriv m F 2):ℂ).re) := by
  let D : ℝ := 2-y
  have hc' : abscissaOfAbsConv (logMul^[m] a) < (2:ℂ).re := by simpa using hc
  have hlogsum := hasSum_re (LSeriesSummable_of_abscissaOfAbsConv_lt_re hc').hasSum
  have hh := hlogsum.mul_left ((D^m)/(m.factorial:ℝ))
  have hterm (n : ℕ) : (D^m/(m.factorial:ℝ))*(LSeries.term (logMul^[m] a) (2:ℂ) n).re=rowTerm a y m n := by
    rw [log_iterate_term,←Complex.natCast_log,←Complex.ofReal_pow,Complex.re_ofReal_mul]
    unfold rowTerm baseTerm D
    rw [mul_pow]
    ring
  have hOpen : IsOpen {z : ℂ | 1<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hEq' : {z : ℂ | 1<z.re}.EqOn F (LSeries a) := fun z hz=>hEq z hz
  have hder := hEq'.iteratedDeriv_of_isOpen hOpen m (by norm_num : (2:ℂ)∈{z : ℂ | 1<z.re})
  rw [LSeries_iteratedDeriv _ hc] at hder
  have hfactor : (m.factorial:ℂ)⁻¹ • ((y:ℂ)-2)^m • ((-1:ℂ)^m * LSeries (logMul^[m] a) 2) =
      ((D^m/(m.factorial:ℝ):ℝ):ℂ)*LSeries (logMul^[m] a) 2 := by
    simp only [smul_eq_mul, ofReal_div,ofReal_pow,ofReal_natCast,div_eq_mul_inv]
    have hd : (D:ℂ)=((y:ℂ)-2)*(-1) := by unfold D; push_cast; ring
    push_cast
    rw [hd,mul_pow]; ring
  rw [hder,hfactor,Complex.re_ofReal_mul]
  rw [show (fun i=>D^m/(m.factorial:ℝ)*(LSeries.term (logMul^[m] a) 2 i).re)=rowTerm a y m from funext hterm] at hh
  exact hh

set_option maxHeartbeats 1400000 in
private theorem column_tsum (a : ℕ→ℂ) (y : ℝ) (n : ℕ) :
    (∑' m,rowTerm a y m n) = (LSeries.term a (y:ℂ) n).re := by
  let D : ℝ := 2-y
  have h_exp := ((NormedSpace.expSeries_div_hasSum_exp (D*Real.log (n:ℝ))).mul_right (baseTerm a n)).tsum_eq
  change _ = _
  rw [show (∑' m,rowTerm a y m n)=Real.exp (D*Real.log (n:ℝ))*baseTerm a n from by
    simpa only [rowTerm,D,Real.exp_eq_exp_ℝ] using h_exp]
  by_cases hn : n=0
  · subst n; simp [baseTerm]
  have hn₀ : (0:ℝ)<n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnc : (n:ℂ)≠0 := by exact_mod_cast hn
  have hpow : ((Real.exp (D*Real.log (n:ℝ)):ℝ):ℂ)=(n:ℂ)^(D:ℂ) := by
    rw [←Complex.ofReal_natCast, ←Complex.ofReal_cpow hn₀.le,Real.rpow_def_of_pos hn₀,mul_comm]
  have he : ((Real.exp (D*Real.log (n:ℝ)):ℝ):ℂ)*LSeries.term a (2:ℂ) n=LSeries.term a (y:ℂ) n := by
    rw [hpow,LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn]
    rw [div_eq_mul_inv,div_eq_mul_inv,←Complex.cpow_neg,←Complex.cpow_neg]
    rw [mul_left_comm,←Complex.cpow_add _ _ hnc]
    congr 2
    unfold D
    push_cast
    ring
  simpa only [Complex.re_ofReal_mul,baseTerm] using congrArg Complex.re he

set_option maxHeartbeats 1400000 in
private theorem swap_summable_totals (R : ℕ→ℕ→ℝ) (hR : ∀ m n,0≤R m n)
    (hSummable : ∀ m,Summable (R m)) (hRows : Summable (fun m=>∑' n,R m n)) :
    Summable (fun n=>∑' m,R m n) := by
  let u (p : ℕ×ℕ) := R p.1 p.2
  let v (p : ℕ×ℕ) := R p.2 p.1
  have hu : Summable u := (summable_prod_of_nonneg (f:=u) (fun p=>hR p.1 p.2)).mpr
    ⟨hSummable,hRows⟩
  have hv : Summable v := hu.comp_injective (Equiv.prodComm ℕ ℕ).injective
  exact ((summable_prod_of_nonneg (f:=v) (fun p=>hR p.2 p.1)).mp hv).2

 



set_option maxHeartbeats 1400000 in
theorem positive_summable_of_extension {a : ℕ→ℂ} (ha : ∀ n,0≤a n)
    (F : ℂ→ℂ) (hF : DifferentiableOn ℂ F {z : ℂ | 0<z.re})
    (hs : ∀ z : ℂ, 1<z.re → LSeriesSummable a z)
    (hEq : ∀ z : ℂ,1<z.re → F z=LSeries a z) {y : ℝ} (hy : 0<y) :
    LSeriesSummable a (y:ℂ) := by
  by_cases hy' : 2<y
  · exact hs _ (by simp; linarith)
  let D := 2-y
  have hD : 0≤D := by dsimp [D]; linarith
  have hy₂ : (y:ℂ) ∈ Metric.ball (2:ℂ) 2 := by
    rw [Metric.mem_ball,Complex.dist_eq]
    have he : (y:ℂ)-2 = ((y-2:ℝ):ℂ) := by push_cast; ring
    rw [he,norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    linarith
  have hBall : Metric.ball (2:ℂ) 2 ⊆ {z : ℂ | 0<z.re} := by
    intro z hz
    rw [Metric.mem_ball,Complex.dist_eq] at hz
    have h := (Complex.abs_re_le_norm (z-2)).trans_lt hz
    simp only [sub_re,re_ofNat] at h
    exact (show 0<z.re by linarith [(abs_lt.mp h).1])
  have hab : abscissaOfAbsConv a ≤ (1:ℝ) :=
    abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun z hz=>hs _ hz)
  have hc : abscissaOfAbsConv a < (2:ℂ).re := hab.trans_lt (by
    exact_mod_cast (by norm_num : (1:ℝ)<(2:ℂ).re))
  let B := baseTerm a
  have hB (n : ℕ) : 0≤B n := (Complex.nonneg_iff.mp
    (LSeries.term_nonneg (ha n) 2)).1
  let R := rowTerm a y
  have hR (m n : ℕ) : 0≤R m n := by
    change 0≤(D*Real.log (n:ℝ))^m/(m.factorial:ℝ)*B n
    exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hD (Real.log_natCast_nonneg n)) _)
      (Nat.cast_nonneg _)) (hB n)
  have hrow (m : ℕ) : HasSum (R m)
      ((((m.factorial:ℂ)⁻¹ • ((y:ℂ)-2)^m • iteratedDeriv m F 2):ℂ).re) :=
    row_hasSum a F y hc hEq m
  have hOuter := hasSum_re (Complex.hasSum_taylorSeries_on_ball (hF.mono hBall) hy₂)
  have hRows : Summable (fun m=>∑' n,R m n) := by
    have he : (fun m=>∑' n,R m n)=(fun m =>
      (((m.factorial:ℂ)⁻¹ • ((y:ℂ)-2)^m • iteratedDeriv m F 2):ℂ).re) :=
      funext fun m=>(hrow m).tsum_eq
    rw [he]; exact hOuter.summable
  have hCols := swap_summable_totals R hR (fun m=>(hrow m).summable) hRows
  have hcol (n : ℕ) : (∑' m,R m n) = (LSeries.term a (y:ℂ) n).re :=
    column_tsum a y n
  have hReal : Summable (fun n => (LSeries.term a (y:ℂ) n).re) :=
    hCols.congr hcol
  have hnorm (n : ℕ) : (LSeries.term a (y:ℂ) n).re = ‖LSeries.term a (y:ℂ) n‖ :=
    Complex.re_eq_norm.mpr (LSeries.term_nonneg (ha n) y)
  exact (hReal.congr hnorm).of_norm

end GoldbachDot.HinzMitsuiLandauLocal

end

section
namespace GoldbachDot.HinzMitsuiRealNonvanishing
open Set Ideal Complex DedekindZetaZeroFree.Odlyzko
open scoped NumberField Classical ComplexOrder BigOperators
open HinzGoldenEuler HinzGoldenEulerBoundary HinzVaughan HinzMitsuiAngle HinzMitsuiModes HinzMitsuiShifted
open HinzMitsuiFiniteEuler HinzMitsuiFiniteContinuation HinzMitsuiNormGrouping
open HinzMitsuiHeatPrincipalMellin HinzMitsuiHeatContinuation HinzMitsuiGridResidue
open HinzMitsuiActualQuadraticCoding HinzMitsuiCodedProduct HinzMitsuiIdealProductNorm
open HinzMitsuiLandauLocal
noncomputable section

set_option maxHeartbeats 1200000 in
local instance : Fact (¬IsSquare (QuadraticAlgebra.discr (1:ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
set_option maxHeartbeats 1200000 in
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

set_option maxHeartbeats 1200000 in
private theorem toGolden_bot : toGoldenIdeals (⊥ : Ideal (𝓞 K))=⊥ := Ideal.map_bot

set_option maxHeartbeats 1200000 in
private theorem toGolden_nonzero (I : NonzeroIdeal K) : toGoldenIdeals I.1≠⊥ := by
  intro h
  exact I.2 (toGoldenIdeals.injective (h.trans toGolden_bot.symm))

 

set_option maxHeartbeats 1200000 in
private theorem transferred_weight_hasSum (w : Ideal GI→ℂ) (h0 : w ⊥=0) (z : ℂ)
    (hw : Summable fun J : Ideal GI ↦ ‖w J*(Ideal.absNorm J:ℂ)^(-z)‖) :
    HasSum (fun I : NonzeroIdeal K ↦ w (toGoldenIdeals I.1)*normPower K z I)
      (LSeries (fun n ↦ ∑ J∈normFiber n,w J) z) := by
  let f := fun J : Ideal (𝓞 K) ↦ w (toGoldenIdeals J)*(Ideal.absNorm J:ℂ)^(-z)
  have hf : HasSum f (LSeries (fun n ↦ ∑ J∈normFiber n,w J) z) := by
    have hG : HasSum (fun J : Ideal GI ↦ w J*(Ideal.absNorm J:ℂ)^(-z))
        (LSeries (fun n ↦ ∑ J∈normFiber n,w J) z) :=
      (weightedCoeff_tsum w h0 z hw) ▸ hw.of_norm.hasSum
    simpa only [Function.comp_def,transport_absNorm,f] using toGoldenIdeals.hasSum_iff.mpr hG
  have hsupp : Function.support f ⊆ {I | I≠⊥} := by
    intro J hJ hj
    exact hJ (by rw [hj]; simp [f,toGolden_bot,h0])
  exact (hasSum_subtype_iff_of_support_subset hsupp).2 hf

set_option maxHeartbeats 1200000 in
theorem principal_nz_hasSum {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (z : ℂ) (hz : 1<z.re) :
    HasSum (fun I : NonzeroIdeal K ↦ principalWeight K I.1*normPower K z I)
      (LSeries (angularCoeff ht hn hr 0) z) := by
  let w := idealMode ht hn hr 0
  have h := transferred_weight_hasSum w (by simp [w,idealMode]) z (goldenAngular_summable ht hn hr 0 z hz)
  have he : (fun I : NonzeroIdeal K ↦ principalWeight K I.1*normPower K z I) =
      fun I : NonzeroIdeal K ↦ w (toGoldenIdeals I.1)*normPower K z I := by
    funext I
    rw [show principalWeight K I.1=1 from ite_eq_right I.2,show w (toGoldenIdeals I.1)=1 from
      HinzGoldenEulerBoundary.mode_zero ht hn hr (toGolden_nonzero I)]
  rw [he]
  exact h

set_option maxHeartbeats 1200000 in
theorem twist_nz_hasSum {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ)
    (hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))=1) (z : ℂ) (hz : 1<z.re) :
    HasSum (fun I : NonzeroIdeal K ↦ (goldenTwistWeight ht hn hr ψ hp) I.1*normPower K z I)
      (LSeries (twistedCoeff ht hn hr ψ 0) z) := by
  let w := twistedIdeal ht hn hr ψ 0
  have hp' : ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave 0 1=1 := by simp [hp,wave]
  have h0 : w ⊥=0 := by simp [w,twistedIdeal]
  obtain ⟨_,hw⟩ := weightedTransport w (twistedIdeal_mul ht hn hr ψ hp')
    (twistedIdeal_one ht hn hr ψ hp') h0 (twistedIdeal_norm_le ht hn hr ψ) z hz
  exact transferred_weight_hasSum w h0 z hw

 


set_option maxHeartbeats 1200000 in
theorem quadratic_nonzero_at_one {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] [NeZero (modulusCard Q)] (ψ : MulChar (GI ⧸ Q) ℂ)
    (hψ : ψ≠1) (hψ₂ : ψ^2=1) (hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))=1) :
    mellinContinuation (twistedCoeff ht hn hr ψ 0) 1≠0 := by
  intro hzero
  obtain ⟨F,hF,hEq⟩ := holomorphic_product_if_zero ht hn hr Q ψ hψ hp hzero
  let g := goldenTwistWeight ht hn hr ψ hp
  let w : NonzeroIdeal K→ℂ := fun I ↦ codeConvolution K g (idealPrimeCode K I)
  let a := normGroup K w
  have hg := goldenTwistWeight_cases ht hn hr ψ hp hψ₂
  have hw₀ (I : NonzeroIdeal K) : 0≤w I := codeConvolution_nonneg K g hg _
  have hw₂ (I : NonzeroIdeal K) : 1≤w (idealSquare K I) := codeConvolution_square K g hg I
  have hL (z : ℂ) (hz : 1<z.re) :
      LSeriesHasSum a z (LSeries (angularCoeff ht hn hr 0) z *
        LSeries (twistedCoeff ht hn hr ψ 0) z) := by
    exact normGroup_hasSum K (code_convolution_norm_hasSum K g
      (principal_nz_hasSum ht hn hr z hz) (twist_nz_hasSum ht hn hr ψ hp z hz))
  have hhalf := positive_summable_of_extension (normGroup_nonneg K hw₀) F hF
    (fun z hz ↦ (hL z hz).LSeriesSummable) (fun z hz ↦ (hEq z hz).trans (hL z hz).LSeries_eq.symm)
    (y:=1/2) (by norm_num)
  exact normGroup_not_summable_half K hw₀ hw₂ hhalf

end
end GoldbachDot.HinzMitsuiRealNonvanishing

end

section
namespace GoldbachDot.HinzMitsuiSiegelTaylor
open scoped NumberField Classical ComplexOrder
open HinzVaughan HinzGoldenEuler HinzMitsuiAngle HinzMitsuiModes HinzMitsuiShifted
  HinzMitsuiFiniteContinuation HinzMitsuiNormGrouping HinzMitsuiActualQuadraticCoding
  HinzMitsuiRealNonvanishing HinzMitsuiCodedProduct
open DedekindZetaZeroFree.Odlyzko

set_option maxHeartbeats 1000000 in
local instance : Fact (¬IsSquare (QuadraticAlgebra.discr (1:ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
set_option maxHeartbeats 1000000 in
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

 



set_option maxHeartbeats 1000000 in
theorem actual_four_positive_series {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {I J : Ideal GI} [Finite (GI⧸I)] [Finite (GI⧸J)] [Finite (GI⧸(I*J))]
    (χ : MulChar (GI⧸I) ℂ) (ψ : MulChar (GI⧸J) ℂ)
    (hχ : χ (Ideal.Quotient.mk I (periodUnit:GI))=1)
    (hψ : ψ (Ideal.Quotient.mk J (periodUnit:GI))=1)
    (hχ₂ : χ^2=1) (hψ₂ : ψ^2=1) :
    ∃ a : ℕ→ℂ, (∀ n,0≤a n) ∧ a 1=1 ∧
      ∀ z : ℂ, 1<z.re → LSeriesHasSum a z
        ((LSeries (angularCoeff ht hn hr 0) z * LSeries (twistedCoeff ht hn hr χ 0) z) *
          (LSeries (twistedCoeff ht hn hr ψ 0) z *
            LSeries (twistedCoeff ht hn hr (commonProductChar χ ψ) 0) z)) := by
  let g := goldenTwistWeight ht hn hr χ hχ
  let h := goldenTwistWeight ht hn hr ψ hψ
  refine ⟨fourNormCoeff K g h, fourNormCoeff_nonneg K g h
    (goldenTwistWeight_cases ht hn hr χ hχ hχ₂) (goldenTwistWeight_cases ht hn hr ψ hψ hψ₂),
    fourNormCoeff_one K g h,?_⟩
  intro z hz
  refine fourNormCoeff_hasSum K g h (principal_nz_hasSum ht hn hr z hz)
    (twist_nz_hasSum ht hn hr χ hχ z hz) (twist_nz_hasSum ht hn hr ψ hψ z hz) ?_
  have hp := commonProductChar_period χ ψ hχ hψ
  have hprod := twist_nz_hasSum ht hn hr (commonProductChar χ ψ) hp z hz
  convert hprod using 1
  funext A
  change (twistedIdeal ht hn hr χ 0 (toGoldenIdeals A.1)*
    twistedIdeal ht hn hr ψ 0 (toGoldenIdeals A.1))*normPower K z A =
      twistedIdeal ht hn hr (commonProductChar χ ψ) 0 (toGoldenIdeals A.1)*normPower K z A
  rw [twistedIdeal_zero_product]

end GoldbachDot.HinzMitsuiSiegelTaylor

end
