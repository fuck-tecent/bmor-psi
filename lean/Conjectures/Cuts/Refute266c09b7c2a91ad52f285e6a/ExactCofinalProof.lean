import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.FinalNumeric
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.SignedCofinalAssembly
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.CommonGoodPage
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.NegativeScaleGlue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset MeasureTheory Filter AnalyticNumberTheory.AdditiveNumberTheory
open scoped Interval
namespace SignedArcs

theorem frozen_kernel_uniform_bounds :
    ∃ C J : ℝ, 0≤C ∧ 0≤J ∧ (∀ v, ‖FrozenPeakWeight.Wfun v‖≤C) ∧
      ∀ X : ℝ, ∀ n : ℤ, ‖wholeWindowKernel X n‖≤J := by
  let C := SchwartzMap.seminorm ℝ 0 0 FrozenPeakWeight.Wsch
  have hc (v : ℝ) : ‖FrozenPeakWeight.Wfun v‖≤C := by
    simpa only [pow_zero,one_mul] using FrozenPeakWeight.Wfun_pow_abs_mul_le 0 v
  have hC := (norm_nonneg _).trans (hc 0)
  let g := fun v => ‖FrozenPeakWeight.Wfun v‖
  have hg := FrozenPeakWeight.integrable_norm_Wfun
  let J := C*(∫ v, g v)
  have hJ : 0≤J := mul_nonneg hC (integral_nonneg (fun _ => norm_nonneg _))
  refine ⟨C,J,hC,hJ,hc,fun X n => ?_⟩
  unfold wholeWindowKernel
  have hf : Continuous (fun v => FrozenPeakWeight.Wfun v^2*e (-(n:ℝ)*(v/X))) := by
    have hW : Continuous FrozenPeakWeight.Wfun := by
      rw [← FrozenPeakWeight.Wsch_coe]
      exact FrozenPeakWeight.Wsch.continuous
    exact (hW.pow 2).mul (continuous_e.comp (continuous_const.mul (continuous_id.div_const X)))
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [show J = ∫ v, C*g v from by rw [integral_const_mul] ]
  refine integral_mono_ae ?_ (hg.const_mul C) ?_
  · apply (hg.const_mul C).mono' hf.norm.aestronglyMeasurable
    filter_upwards with x
    simp only [Real.norm_of_nonneg (norm_nonneg _),norm_mul,norm_pow,norm_e,mul_one]
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)
  · filter_upwards with x
    simp only [norm_mul,norm_pow,norm_e,mul_one]
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)

private theorem minus_half_scale (a x z E : ℝ) (k : ℕ)
    (h : E≤(a/2)*x/z^k) : -(a*x)/z^k+E≤ -(a/2)*x/z^k := by
  have he : -(a*x)/z^k = -2*((a/2)*x/z^k) := by ring
  rw [he,show -(a/2)*x/z^k = -(a/2*x/z^k) by ring]
  linarith only [h]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 10000 in
theorem exact_frozen_negative_witness :
    ∃ r : ℝ, 0<r ∧ ∃ᶠ N : ℕ in atTop, ∃ n : ℕ, Even n ∧ 9*N≤10*n ∧ 10*n≤11*N ∧
      (frozenSignedPeak N n).re ≤ -r*(N:ℝ)/(Real.log (Real.log N))^(10000:ℝ) := by
  obtain ⟨_,P,c,_,_,hP,hc,hpage⟩ := cofinal_integer_page_choice
  obtain ⟨d,hd,hcand⟩ := eventual_frozen_cofactor_candidates
  obtain ⟨A,B,hA,hB,hA',hB'⟩ := frozen_wc_bounds
  obtain ⟨C,J,hC,hJ,hW,hJ'⟩ := frozen_kernel_uniform_bounds
  obtain ⟨D,hD,hwind⟩ := annulus_kernel_completion_fixed_one
  let j := Real.exp (-7200)/10
  have hj : 0<j := by positivity
  let ε := j*d/2
  have hε : 0<ε := by positivity
  refine ⟨ε/2,by positivity,cofinal_frozen_witness_of_annular ε hε 10000 ?_⟩
  have hnat : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hq := hnat.eventually (eventual_frozen_cutoff_fit 1000)
  have hq3 := hnat.eventually (frozenQ_tendsto.eventually_ge_atTop 3)
  have hlog := (Real.tendsto_log_atTop.comp hnat).eventually_gt_atTop 1
  have hnum := hnat.eventually (eventual_good_major_error_budget P c A B C D J ε
    hP hc hA hB hC hD hJ hε 10000)
  have hh := ((((hcand.and hq).and hq3).and hlog).and hnum)
  apply (hpage.and_eventually hh).mono
  intro N hh
  obtain ⟨⟨K,hK₂,hN₂,hlo,hhi,hchar,hψ⟩,⟨⟨⟨⟨hcand,hq⟩,hq3⟩,hlog⟩,hnum⟩⟩ := hh
  let X : ℝ := N
  let Q := frozenQ X
  let U := max (7*Real.sqrt X) (P*X*Real.exp (-c*Real.sqrt (Real.log (Real.sqrt X))))
  let E := smoothPageError X K U A B
  let H := 32*Real.exp 1*(⌊K^(1/4:ℝ)⌋₊:ℝ)^(-(1/2:ℝ)) + 34*Real.exp 1/(K-1)
  have hX0 : 0<X := by dsimp [X]; exact_mod_cast (show 0<N by omega)
  have hN1 : 1≤N := by omega
  have hK1 : 1≤K := by linarith
  have hU : 0≤U := le_trans (by positivity : 0≤7*Real.sqrt X) (le_max_left ..)
  have hlog' : 1<Real.log X := hlog
  have hqle : (Q:ℝ)≤(Real.log X)^1000 := Nat.floor_le (pow_nonneg (by linarith) _)
  obtain ⟨h1Q,hQK,hwidth,hsep,hwide⟩ := hq K hlo hhi
  obtain ⟨hK3,herr⟩ := hnum K hlo hhi
  obtain ⟨F,hF,hcand'⟩ := hcand K hlo hhi hK3
  let FI := F.image (fun n : ℕ => (n:ℤ))
  refine ⟨K,FI,hlo,hhi,?_,?_⟩
  · have hi : Function.Injective (fun n : ℕ => (n:ℤ)) := fun _ _ h => Int.ofNat.inj h
    simpa only [FI,Finset.card_image_of_injective _ hi] using hF
  · intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨he,hloN,hhiN,hTail,hL,hH⟩ := hcand' n hn
    have hn0 : n≠0 := by omega
    refine ⟨Int.natCast_nonneg n,by simpa,by simpa,by simpa,?_⟩
    let T := ∑' q : {q : ℕ // Squarefree q ∧ Q<q}, SignedRamanujan.coeff n q.val
    let Jn := wholeWindowKernel X (n:ℤ)
    have hJn : ‖Jn‖≤J := hJ' X (n:ℤ)
    have hwindow : (((n:ℤ):ℝ)/X) ∈ Set.Icc (9/10:ℝ) (11/10) := by
      constructor
      · apply (le_div_iff₀ hX0).mpr
        have hl : (9:ℝ)*(N:ℝ)≤10*(n:ℝ) := by exact_mod_cast hloN
        push_cast
        change 9/10*X≤(n:ℝ)
        linarith only [hl]
      · apply (div_le_iff₀ hX0).mpr
        have hh' : (10:ℝ)*(n:ℝ)≤11*(N:ℝ) := by exact_mod_cast hhiN
        push_cast
        change (n:ℝ)≤11/10*X
        linarith only [hh']
    have hJr : j≤Jn.re := winningWindowKernel X (n:ℤ) hwindow
    have hTail' : T≤-d/(Real.log ((3*(Q:ℝ)/8)^(1/(10000:ℝ))))^(10000:ℕ) := by
      have hh' : 3*(Q:ℝ)/8=(3/8:ℝ)*(Q:ℝ) := by ring
      rw [hh']
      exact hTail
    have hmain := negative_scale_glue (Real.log X) X T Jn.re d j Q 10000 (by decide) hlog'
      hq3 hqle hX0.le hd hj hJr hTail'
    have hAnn := integrated_good_major hN1 h1Q hn0 (K:=K) (U:=U)
      (L:=68*Real.exp 1) (H:=H) (D:=D) (C:=C) (A:=A) (B:=B)
      hK1 hsep hwide hQK hwidth hU hD hA hB hC hA' hB' hW hψ
      (fun k hk q _ hqK χ hχ => hchar k hk hqK χ hχ)
      (fun R hR => hwind X (n:ℤ) R hR) hL hH
    dsimp only at hAnn herr
    let ann := grownAnnulus (windowLogPrimeSum FrozenPeakWeight.wc X) (smallArc X Q)
      (grownArc X K) (n:ℤ)
    let main := (X:ℂ)*((T:ℂ)*Jn)
    have hH : 0≤H := by
      dsimp [H]
      have hK0 : 0<K-1 := by linarith
      positivity
    have hBound : ‖ann-main‖≤ε*X/(Real.log (Real.log X))^10000 := by
      have h1 : H*(D+‖Jn‖)≤H*(D+J) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hJn D) hH
      have h2 : X*((68*Real.exp 1)*(D/Real.sqrt K+D/(Q:ℝ))+H*(D+‖Jn‖))≤
          X*((68*Real.exp 1)*(D/Real.sqrt K+D/(Q:ℝ))+H*(D+J)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right h1 _) hX0.le
      exact hAnn.trans ((add_le_add_right h2 (2*(E*(2*(X*C)+E)*(4*K^2/X)))).trans herr)
    have hRe : main.re = X*Jn.re*T := by
      simp only [main,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      ring
    have hR := (Complex.re_le_norm (ann-main)).trans hBound
    rw [Complex.sub_re,hRe] at hR
    have hsum : ann.re≤-(j*d*X)/(Real.log (Real.log X))^10000+
        ε*X/(Real.log (Real.log X))^10000 := by
      apply le_trans (sub_le_iff_le_add.1 hR)
      simpa only [add_comm] using add_le_add_left hmain _
    change ann.re≤_
    apply hsum.trans
    have hh₀ : ε*X/(Real.log (Real.log X))^10000 ≤ ((j*d)/2)*X/(Real.log (Real.log X))^10000 := le_rfl
    simpa only [ε] using minus_half_scale (j*d) X (Real.log (Real.log X))
      (ε*X/(Real.log (Real.log X))^10000) 10000 hh₀

end SignedArcs
