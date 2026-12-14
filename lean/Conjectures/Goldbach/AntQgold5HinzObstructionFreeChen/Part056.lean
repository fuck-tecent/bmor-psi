import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part055
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence

section
namespace GoldbachDot.HinzMitsuiHeatNormGrouping
open Set HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiShifted HinzMitsuiHeatIdeal
  HinzMitsuiHeatResidues HinzMitsuiGridResidue HinzMitsuiNormGrouping HinzMitsuiFiniteContinuation
open scoped Classical BigOperators

noncomputable def normHeatTerm (c : ℕ→ℂ) (τ : ℝ) (n : ℕ) : ℂ :=
  (Real.exp (-τ*n):ℂ)*c n

private theorem idealHeatTerm_bot {r s τ : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ) : idealHeatTerm ht hn hr τ ψ ⊥=0 := by
  simp [idealHeatTerm,twistedIdeal]

theorem norm_fiber_hasSum {r s τ : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ) (n : ℕ) :
    HasSum (fun J : {J : Ideal GI // Ideal.absNorm J=n} ↦ idealHeatTerm ht hn hr τ ψ J)
      (normHeatTerm (twistedCoeff ht hn hr ψ 0) τ n) := by
  let emb : (↥(normFiber n)) ↪ {J : Ideal GI // Ideal.absNorm J=n} :=
    ⟨fun J ↦ ⟨J.1,(mem_normFiber.mp J.2).2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : {J : Ideal GI // Ideal.absNorm J=n} ↦ z.1) h)⟩
  let S := (normFiber n).attach.map emb
  have hzero (J : {J : Ideal GI // Ideal.absNorm J=n}) (hJ : J∉S) :
      idealHeatTerm ht hn hr τ ψ J=0 := by
    have hJ0 : J.1=⊥ := by
      by_contra h
      have hmem : J.1 ∈ normFiber n := mem_normFiber.mpr ⟨h,J.2⟩
      apply hJ
      exact Finset.mem_map.mpr ⟨⟨J.1,hmem⟩,Finset.mem_attach _ _,Subtype.ext rfl⟩
    rw [hJ0,idealHeatTerm_bot]
  have hsum : HasSum (fun J : {J : Ideal GI // Ideal.absNorm J=n} ↦ idealHeatTerm ht hn hr τ ψ J)
      (∑ J∈S, idealHeatTerm ht hn hr τ ψ J) := hasSum_sum_of_ne_finset_zero hzero
  have hval : (∑ J∈S, idealHeatTerm ht hn hr τ ψ J)=normHeatTerm (twistedCoeff ht hn hr ψ 0) τ n := by
    rw [show S=(normFiber n).attach.map emb from rfl,Finset.sum_map]
    unfold normHeatTerm twistedCoeff
    rw [Finset.mul_sum]
    rw [←Finset.sum_attach (normFiber n)]
    apply Finset.sum_congr rfl
    intro J _
    have hJ := (mem_normFiber.mp J.2).2
    change idealHeatTerm ht hn hr τ ψ J.1=
      (Real.exp (-τ*(n:ℝ)):ℂ)*twistedIdeal ht hn hr ψ 0 J.1
    rw [idealHeatTerm,normI_eq_absNorm,hJ]
  exact hval ▸ hsum

 

theorem norm_heat_hasSum {r s τ : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hτ : 0<τ)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] [NeZero (modulusCard Q)] (ψ : MulChar (GI ⧸ Q) ℂ)
    (hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))=1) :
    HasSum (normHeatTerm (twistedCoeff ht hn hr ψ 0) τ) (finiteGridHeat r s τ Q ψ) := by
  have h := ideal_heat_hasSum ht hn hr hτ Q ψ hp
  exact ((Equiv.sigmaFiberEquiv (fun J : Ideal GI ↦ Ideal.absNorm J)).hasSum_iff.mpr h).sigma
    (fun n ↦ norm_fiber_hasSum ht hn hr ψ n)

theorem zero_twistedCoeff {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ) :
    twistedCoeff ht hn hr ψ 0 0=0 := by
  unfold twistedCoeff
  apply Finset.sum_eq_zero
  intro J hJ
  have h := mem_normFiber.mp hJ
  have hN := HinzDivisorEnergy.normI_ge_one h.1
  rw [normI_eq_absNorm,h.2,Nat.cast_zero] at hN
  norm_num at hN

end GoldbachDot.HinzMitsuiHeatNormGrouping

end

section
namespace GoldbachDot.HinzMitsuiHeatDecay
open Set Filter Asymptotics HinzVaughan HinzMitsuiAngle HinzMitsuiHeatNormGrouping
  HinzMitsuiFiniteContinuation HinzMitsuiGridResidue HinzMitsuiHeatResidues
  HinzMitsuiHeatRemoteEnvelope HinzMitsuiHeatGoldenCell
open scoped Topology

noncomputable def normHeat (c : ℕ→ℂ) (τ : ℝ) : ℂ :=
  ∑' n, normHeatTerm c τ n

private theorem norm_heatTerm_norm (c : ℕ→ℂ) (τ : ℝ) (n : ℕ) :
    ‖normHeatTerm c τ n‖=Real.exp (-τ*n)*‖c n‖ := by
  rw [normHeatTerm,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem norm_heatTerm_le {c : ℕ→ℂ} {t u : ℝ} (h : u≤t) (n : ℕ) :
    ‖normHeatTerm c t n‖ ≤ ‖normHeatTerm c u n‖ := by
  simp only [norm_heatTerm_norm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)])) (norm_nonneg _)

theorem normHeat_continuousOn {c : ℕ→ℂ}
    (hs : ∀ t>0, Summable (normHeatTerm c t)) : ContinuousOn (normHeat c) (Ioi 0) := by
  intro t ht
  have ht' : 0<t := ht
  let u := t/2
  have hu : 0<u := by dsimp [u]; positivity
  unfold normHeat
  apply tendsto_tsum_of_dominated_convergence (bound:=fun n ↦ ‖normHeatTerm c u n‖)
    (summable_norm_iff.mpr (hs u hu))
  · intro n
    have hcont : Continuous (fun v : ℝ ↦ normHeatTerm c v n) := by
      unfold normHeatTerm
      fun_prop
    exact hcont.continuousAt.continuousWithinAt
  · have he : ∀ᶠ v : ℝ in 𝓝[Ioi (0:ℝ)] t, u≤v :=
      nhdsWithin_le_nhds (le_mem_nhds (by dsimp [u]; linarith))
    exact he.mono fun _ hv n ↦ norm_heatTerm_le hv n

theorem normHeat_exponential {c : ℕ→ℂ} (h0 : c 0=0)
    (hs : Summable (normHeatTerm c (1/2))) :
    normHeat c =O[atTop] (fun τ : ℝ ↦ Real.exp (-(1/2:ℝ)*τ)) := by
  let C := ∑' n, ‖normHeatTerm c (1/2) n‖
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with τ hτ
  have hbound (n : ℕ) :
      ‖normHeatTerm c τ n‖≤Real.exp (-(1/2:ℝ)*τ)*‖normHeatTerm c (1/2) n‖ := by
    cases n with
    | zero => simp [normHeatTerm,h0]
    | succ n =>
      rw [norm_heatTerm_norm,norm_heatTerm_norm,←mul_assoc,←Real.exp_add]
      have hn : (1:ℝ)≤(n+1:ℕ) := by exact_mod_cast Nat.le_add_left 1 n
      have h := mul_nonneg (by linarith : 0≤τ-1/2) (by linarith : 0≤((n+1:ℕ):ℝ)-1)
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith only [h,hτ])) (norm_nonneg _)
  have hSn := summable_norm_iff.mpr hs
  apply (tsum_of_norm_bounded (hSn.mul_left (Real.exp (-(1/2:ℝ)*τ))).hasSum hbound).trans
  rw [tsum_mul_left,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact le_of_eq (mul_comm _ _)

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

theorem finiteGridHeat_small {r s b : ℝ} (hr : 1<r) (hrs : r≠s) (hb : 0<b)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] [NeZero (modulusCard Q)] (ψ : MulChar (GI ⧸ Q) ℂ)
    (hψ : ψ≠1) : (fun τ ↦ finiteGridHeat r s τ Q ψ) =O[𝓝[>] (0:ℝ)] (· ^(-b)) := by
  let m : ℝ := modulusCard Q
  let P := Real.log (r^2)
  let T := inverseBound r s
  let A := embeddingCLM r s
  let J := ⌈shape P T A+2⌉₊
  let B := 6*(2*(J:ℝ)+1)^2
  let C := 8*envelopeConstant P T A
  let k := 2*(distanceScale P T)^2/m^2
  have hm : 0<m := by
    change (0:ℝ)<(Nat.card (GI ⧸ Q):ℝ)
    exact_mod_cast (Nat.card_pos : 0<Nat.card (GI ⧸ Q))
  have hT : 0<T := inverseBound_pos _ _
  have hC : 0≤C := mul_nonneg (by norm_num) (envelopeConstant_nonneg P hT.le A)
  have hB : 0≤B := by dsimp [B]; positivity
  have hk : 0≤k := by dsimp [k]; positivity
  refine IsBigO.of_bound (m^2*(B+C*(Real.log (1+k)+b⁻¹))) ?_
  have ht₀ : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have ht₁ : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t≤1 :=
    nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [ht₀,ht₁] with τ hτ hτ₁
  have hd : 0<distanceScale P T := by unfold distanceScale; positivity
  have hpow : 1≤τ^(-b) := by
    rw [Real.rpow_def_of_pos hτ]
    exact Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (Real.log_nonpos hτ.le hτ₁) (neg_nonpos.mpr hb.le))
  have h := finiteGridHeat_bound hr hrs hτ Q ψ hψ
  change ‖finiteGridHeat r s τ Q ψ‖ ≤ m^2*(B+C*Real.log (1+(gaussianScale P T τ m)⁻¹)) at h
  rw [show (gaussianScale P T τ m)⁻¹=k/τ by dsimp [k,gaussianScale]; field_simp] at h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hτ.le _)]
  refine h.trans ?_
  calc
    _ ≤ m^2*(B*τ^(-b)+C*((Real.log (1+k)+b⁻¹)*τ^(-b))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hB)
          (mul_le_mul_of_nonneg_left (log_inv_scale hτ hτ₁ hk hb) hC)) (sq_nonneg m)
    _ = _ := by ring

end GoldbachDot.HinzMitsuiHeatDecay

end

section
namespace GoldbachDot.HinzMitsuiHeatMellinAtom
open Set MeasureTheory HinzMitsuiHeatNormGrouping

noncomputable def mellinAtom (c : ℕ→ℂ) (z : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (t:ℂ)^(z-1)*normHeatTerm c t n

private theorem mellinAtom_scaled (c : ℕ→ℂ) (z : ℂ) (n : ℕ) :
    mellinAtom c z n = fun t : ℝ ↦ (t:ℂ)^(z-1) • ((c n) • (Real.exp (-((n:ℝ)*t)):ℂ)) := by
  funext t
  rw [mellinAtom,normHeatTerm,show -t*(n:ℝ)=-((n:ℝ)*t) by ring]
  simp only [smul_eq_mul]
  ring

private theorem mellinConv_exp {z : ℂ} (hz : 0<z.re) :
    MellinConvergent (fun t : ℝ ↦ (Real.exp (-t):ℂ)) z := by
  simpa only [MellinConvergent,smul_eq_mul,mul_comm] using Complex.GammaIntegral_convergent hz

theorem mellinAtom_integrable {c : ℕ→ℂ} (h0 : c 0=0) {z : ℂ} (hz : 0<z.re) (n : ℕ) :
    IntegrableOn (mellinAtom c z n) (Ioi 0) := by
  by_cases hn : n=0
  · subst n
    rw [show mellinAtom c z 0=(fun _ : ℝ ↦ 0) by funext t; simp [mellinAtom,normHeatTerm,h0]]
    exact integrable_zero _ _ _
  · have hn' : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h := ((MellinConvergent.comp_mul_left (f:=fun t : ℝ ↦ (Real.exp (-t):ℂ)) (s:=z) hn').mpr
      (mellinConv_exp hz)).const_smul (c n)
    rw [mellinAtom_scaled]
    exact h

theorem mellinAtom_integral {c : ℕ→ℂ} (h0 : c 0=0) {z : ℂ} (hz : 0<z.re) (n : ℕ) :
    (∫ t in Ioi 0, mellinAtom c z n t) = Complex.Gamma z * LSeries.term c z n := by
  by_cases hn : n=0
  · subst n; simp [mellinAtom,normHeatTerm,h0]
  · have hn' : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h := mellin_comp_mul_left (fun t : ℝ ↦ (Real.exp (-t):ℂ)) z hn'
    calc
      _ = mellin (fun t : ℝ ↦ (c n) • (Real.exp (-((n:ℝ)*t)):ℂ)) z := by
        rw [mellinAtom_scaled,mellin]
      _ = c n • ((n:ℂ)^(-z) • Complex.Gamma z) := by
        rw [mellin_const_smul,h,←Complex.GammaIntegral_eq_mellin,←Complex.Gamma_eq_integral hz,
          Complex.ofReal_natCast]
      _ = _ := by rw [LSeries.term_def₀ h0]; simp only [smul_eq_mul]; ring

private theorem normAtom_eq_absAtom (c : ℕ→ℂ) (z : ℂ) (n : ℕ) {t : ℝ} (ht : 0<t) :
    (‖mellinAtom c z n t‖:ℂ) =
      mellinAtom (fun n ↦ (‖c n‖:ℂ)) (z.re:ℂ) n t := by
  rw [mellinAtom,normHeatTerm,norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht,
    Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Complex.sub_re,Complex.one_re]
  rw [mellinAtom,normHeatTerm,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_cpow ht.le]
  push_cast
  ring

private theorem term_norm_eq_absTerm (c : ℕ→ℂ) (z : ℂ) (n : ℕ) :
    (‖LSeries.term c z n‖:ℂ) = LSeries.term (fun n ↦ (‖c n‖:ℂ)) (z.re:ℂ) n := by
  by_cases hn : n=0
  · simp [hn]
  · have hn' : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,norm_div,←Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn',←Complex.ofReal_cpow hn'.le,Complex.ofReal_div]

theorem mellinAtom_integral_norm {c : ℕ→ℂ} (h0 : c 0=0) {z : ℂ} (hz : 0<z.re) (n : ℕ) :
    (∫ t in Ioi 0, ‖mellinAtom c z n t‖) = Real.Gamma z.re * ‖LSeries.term c z n‖ := by
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal,Complex.ofReal_mul,
    setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ normAtom_eq_absAtom c z n ht)]
  rw [mellinAtom_integral (by simp [h0]) (by simpa using hz),Complex.Gamma_ofReal,term_norm_eq_absTerm]

end GoldbachDot.HinzMitsuiHeatMellinAtom

end

section
namespace GoldbachDot.HinzMitsuiHeatContinuation
open Set Filter Asymptotics MeasureTheory
open HinzVaughan HinzMitsuiAngle HinzMitsuiHeatNormGrouping HinzMitsuiHeatDecay
  HinzMitsuiHeatMellinAtom HinzMitsuiFiniteContinuation HinzMitsuiGridResidue HinzMitsuiHeatResidues
open scoped Topology

 

theorem mellin_normHeat_eq {c : ℕ→ℂ} (h0 : c 0=0) {z : ℂ} (hz : 0<z.re)
    (hs : LSeriesSummable c z) : mellin (normHeat c) z = Complex.Gamma z * LSeries c z := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hin (n : ℕ) : Integrable (mellinAtom c z n) μ := mellinAtom_integrable h0 hz n
  have hsum : Summable fun n ↦ ∫ t, ‖mellinAtom c z n t‖ ∂μ := by
    have hs' : Summable (fun n ↦ ‖LSeries.term c z n‖) := summable_norm_iff.mpr hs
    exact (hs'.mul_left (Real.Gamma z.re)).congr (fun n ↦ (mellinAtom_integral_norm h0 hz n).symm)
  calc
    _ = ∫ t in Ioi 0, ∑' n, mellinAtom c z n t := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ ?_)
      change (t:ℂ)^(z-1) • normHeat c t = _
      simp only [normHeat,mellinAtom,tsum_mul_left,smul_eq_mul]
    _ = ∑' n, ∫ t in Ioi 0, mellinAtom c z n t :=
      (integral_tsum_of_summable_integral_norm hin hsum).symm
    _ = _ := by
      simp only [mellinAtom_integral h0 hz,tsum_mul_left,LSeries]

noncomputable def mellinContinuation (c : ℕ→ℂ) (z : ℂ) : ℂ :=
  mellin (normHeat c) z / Complex.Gamma z

 

theorem zero_frequency_mellin_holomorphic {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] [NeZero (modulusCard Q)] (ψ : MulChar (GI ⧸ Q) ℂ)
    (hψ : ψ≠1) (hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))=1) :
    DifferentiableOn ℂ (mellinContinuation (twistedCoeff ht hn hr ψ 0)) {z : ℂ | 0<z.re} := by
  let c := twistedCoeff ht hn hr ψ 0
  have h0 : c 0=0 := zero_twistedCoeff ht hn hr ψ
  have huv (τ : ℝ) (hτ : 0<τ) := norm_heat_hasSum ht hn hr hτ Q ψ hp
  have hsum (τ : ℝ) (hτ : 0<τ) : Summable (normHeatTerm c τ) := (huv τ hτ).summable
  have hco : LocallyIntegrableOn (normHeat c) (Ioi 0) :=
    (normHeat_continuousOn hsum).locallyIntegrableOn measurableSet_Ioi
  have hlarge := normHeat_exponential h0 (hsum (1/2) (by norm_num))
  have hpos : ∀ᶠ τ : ℝ in 𝓝[>] (0:ℝ), τ ∈ Ioi 0 := self_mem_nhdsWithin
  have heq : (fun τ ↦ finiteGridHeat r s τ Q ψ) =ᶠ[𝓝[>] (0:ℝ)] normHeat c :=
    hpos.mono (fun τ hτ ↦ (huv τ hτ).tsum_eq.symm)
  have hrs : r≠s := by intro hh; rw [←hh] at ht; linarith
  intro z hz
  change 0<z.re at hz
  have hsmall := (finiteGridHeat_small hr hrs (show 0<z.re/2 by positivity) Q ψ hψ).congr' heq
    (EventuallyEq.rfl)
  have hd := mellin_differentiableAt_of_isBigO_rpow_exp
    (by norm_num : 0<(1/2:ℝ)) hco hlarge hsmall (show z.re/2<z.re by linarith)
  have hG : DifferentiableAt ℂ Complex.Gamma z :=
    Complex.differentiableAt_Gamma z (fun m hm ↦ by
      have := congrArg Complex.re hm
      simp only [Complex.neg_re,Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α:=ℝ) m])
  exact (hd.div hG (Complex.Gamma_ne_zero_of_re_pos hz)).differentiableWithinAt

 

theorem zero_frequency_mellin_agrees {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ)
    {z : ℂ} (hz : 1<z.re) :
    mellinContinuation (twistedCoeff ht hn hr ψ 0) z = LSeries (twistedCoeff ht hn hr ψ 0) z := by
  have hz' : 0<z.re := zero_lt_one.trans hz
  unfold mellinContinuation
  rw [mellin_normHeat_eq (zero_twistedCoeff ht hn hr ψ) hz' (twistedCoeff_summable ht hn hr ψ 0 hz),
    mul_comm, mul_div_cancel_right₀ _ (Complex.Gamma_ne_zero_of_re_pos hz')]

end GoldbachDot.HinzMitsuiHeatContinuation

end

section
namespace GoldbachDot.HinzMitsuiHeatPole
open Set Filter Asymptotics MeasureTheory HinzMitsuiHeatContinuation HinzMitsuiHeatDecay
open scoped Topology Classical

 

noncomputable def heatPole (ρ : ℂ) (t : ℝ) : ℂ :=
  ρ * (Ioc (0:ℝ) 1).indicator (fun u ↦ (u:ℂ)^(-1:ℂ)) t

noncomputable def heatResidual (H : ℝ→ℂ) (ρ : ℂ) (t : ℝ) : ℂ :=
  H t-heatPole ρ t

noncomputable def poleCleared (H : ℝ→ℂ) (ρ : ℂ) (z : ℂ) : ℂ :=
  ((z-1)*mellin (heatResidual H ρ) z+ρ)/Complex.Gamma z

theorem heatPole_hasMellin (ρ : ℂ) {z : ℂ} (hz : 1<z.re) :
    HasMellin (heatPole ρ) z (ρ/(z-1)) := by
  have h := hasMellin_cpow_Ioc (-1:ℂ) (s:=z) (by
    simp only [Complex.neg_re,Complex.one_re]
    linarith)
  have hh := hasMellin_const_smul h.1 ρ
  refine ⟨?_,?_⟩
  · simpa only [heatPole,MellinConvergent,smul_eq_mul] using hh.1
  · change mellin (fun t : ℝ ↦ ρ*(Ioc (0:ℝ) 1).indicator (fun u ↦ (u:ℂ)^(-1:ℂ)) t) z =
      ρ/(z-1)
    simpa only [h.2,smul_eq_mul,mul_one_div,sub_eq_add_neg] using hh.2

theorem heatPole_locallyIntegrable (ρ : ℂ) :
    LocallyIntegrableOn (heatPole ρ) (Ioi (0:ℝ)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ ρ/(t:ℂ)) (Ioi 0) := by
    exact continuousOn_const.div Complex.continuous_ofReal.continuousOn (fun t ht ↦
      Complex.ofReal_ne_zero.mpr (ne_of_gt ht))
  apply (hcont.locallyIntegrableOn measurableSet_Ioi).mono
  · unfold heatPole
    have hρ : Measurable (fun _ : ℝ ↦ ρ) := measurable_const
    exact (hρ.mul
      ((Complex.continuous_ofReal.measurable.pow_const _).indicator measurableSet_Ioc)).aestronglyMeasurable
  · exact ae_of_all _ (fun t ↦ by
      by_cases ht : t∈Ioc (0:ℝ) 1
      · simp [heatPole,indicator_of_mem ht,Complex.cpow_neg_one,smul_eq_mul,div_eq_mul_inv]
      · simp [heatPole,indicator_of_notMem ht, norm_div, div_nonneg])

theorem heatResidual_small {H : ℝ→ℂ} {ρ : ℂ} {b : ℝ}
    (h : (fun t : ℝ ↦ H t-ρ/(t:ℂ)) =O[𝓝[>] (0:ℝ)] (· ^(-b))) :
    heatResidual H ρ =O[𝓝[>] (0:ℝ)] (· ^(-b)) := by
  have h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioi (0:ℝ) := self_mem_nhdsWithin
  have h₁ : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t≤1 :=
    nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ)<1))
  apply h.congr' _ EventuallyEq.rfl
  filter_upwards [h₀,h₁] with t ht ht₁
  simp [heatResidual,heatPole,indicator_of_mem (show t∈Ioc (0:ℝ) 1 from ⟨ht,ht₁⟩),
    Complex.cpow_neg_one,smul_eq_mul,div_eq_mul_inv]

theorem heatResidual_large {H : ℝ→ℂ} {ρ : ℂ} {a : ℝ}
    (h : H =O[atTop] (fun t : ℝ ↦ Real.exp (-a*t))) :
    heatResidual H ρ =O[atTop] (fun t : ℝ ↦ Real.exp (-a*t)) := by
  apply h.congr' _ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have hnt : t∉Ioc (0:ℝ) 1 := fun hh ↦ (not_le_of_gt ht) hh.2
  simp [heatResidual,heatPole,indicator_of_notMem hnt]

 

theorem poleCleared_holomorphic {H : ℝ→ℂ} {ρ : ℂ} {a : ℝ} (ha : 0<a)
    (hco : LocallyIntegrableOn H (Ioi 0))
    (hlarge : H =O[atTop] (fun t : ℝ ↦ Real.exp (-a*t)))
    (hsmall : ∀ (b : ℝ), 0<b → (fun t : ℝ ↦ H t-ρ/(t:ℂ)) =O[𝓝[>] (0:ℝ)] (· ^(-b))) :
    DifferentiableOn ℂ (poleCleared H ρ) {z : ℂ | 0<z.re} := by
  have hco' : LocallyIntegrableOn (heatResidual H ρ) (Ioi 0) :=
    hco.sub (heatPole_locallyIntegrable ρ)
  intro z hz
  change 0<z.re at hz
  have hd := mellin_differentiableAt_of_isBigO_rpow_exp ha hco' (heatResidual_large hlarge)
    (heatResidual_small (hsmall (z.re/2) (by positivity))) (s:=z) (by linarith)
  have hG : DifferentiableAt ℂ Complex.Gamma z :=
    Complex.differentiableAt_Gamma z (fun m hm ↦ by
      have := congrArg Complex.re hm
      simp only [Complex.neg_re,Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α:=ℝ) m])
  exact (((differentiableAt_id.sub_const 1).mul hd).add_const ρ |>.div hG
    (Complex.Gamma_ne_zero_of_re_pos hz)).differentiableWithinAt

 
theorem poleCleared_agrees_mellin {H : ℝ→ℂ} (ρ : ℂ) {z : ℂ} (hz : 1<z.re)
    (hres : MellinConvergent (heatResidual H ρ) z) :
    poleCleared H ρ z = (z-1)*(mellin H z/Complex.Gamma z) := by
  have h := heatPole_hasMellin ρ hz
  have hs := hasMellin_add hres h.1
  have he : (fun t ↦ heatResidual H ρ t+heatPole ρ t)=H := by
    funext t; exact sub_add_cancel _ _
  rw [he,h.2] at hs
  have hz' : z-1≠0 := by
    intro hh
    have hh' := congrArg Complex.re hh
    simp only [Complex.sub_re,Complex.one_re,Complex.zero_re] at hh'
    linarith
  unfold poleCleared
  rw [hs.2]
  field_simp

theorem poleCleared_agrees_LSeries {c : ℕ→ℂ} (h0 : c 0=0) (ρ : ℂ)
    {z : ℂ} (hz : 1<z.re) (hs : LSeriesSummable c z)
    (hres : MellinConvergent (heatResidual (normHeat c) ρ) z) :
    poleCleared (normHeat c) ρ z = (z-1)*LSeries c z := by
  rw [poleCleared_agrees_mellin ρ hz hres,mellin_normHeat_eq h0 (zero_lt_one.trans hz) hs,
    mul_comm (Complex.Gamma z),mul_div_cancel_right₀ _ (Complex.Gamma_ne_zero_of_re_pos (zero_lt_one.trans hz))]

end GoldbachDot.HinzMitsuiHeatPole

end
