import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Delta
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.DirectKernelBound
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.DiskBounds
open scoped Topology Classical
open Complex Set Metric
open GouMainAnalytic GouMainParity GouParityRecovery GouDoubleMellin GouDirectKernelBound
namespace GouResidual
noncomputable section

def directWeighted (q:ℕ) [NeZero q] (a b s t:ℂ) : ℂ :=
  doubleMellin s t*((Me q 0:ℂ)-(Me q 1:ℂ))*directPiece q a b s t

def residual (q:ℕ) [NeZero q] (a b s t:ℂ) : ℂ :=
  GouParityError.weightedError q a b s t+directWeighted q a b s t

theorem residual_eq (q:ℕ) [NeZero q] (hq:1<q) (a b s t:ℂ)
    (ha:0<a.re) (ha1:a.re<1) (hb:0<b.re) (hb1:b.re<1)
    (hlo:1<a.re+b.re) (hhi:a.re+b.re<2) :
    residual q a b s t=doubleMellin s t*(parityRatio q a b s t-
      signedH q a b*Z q (2-a-b)*B q (1-b) (1-a) s t) := by
  rw [residual,weighted_error_eq q hq a b s t ha ha1 hb hb1 hlo hhi]
  unfold directWeighted directPiece parityMain
  ring

theorem direct_curve_diff (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q]
    {U:Set ℂ} (hU:IsOpen U) {a b:ℂ→ℂ} (ha:DifferentiableOn ℂ a U) (hb:DifferentiableOn ℂ b U)
    (haR:∀z∈U,1/4<(a z).re ∧ (a z).re<3/4)
    (hbR:∀z∈U,1/4<(b z).re ∧ (b z).re<3/4)
    (hab:∀z∈U,1<(a z).re+(b z).re) (s t:ℂ) (hs:1/2<s.re) (ht:1/2<t.re) :
    DifferentiableOn ℂ (fun z=>directWeighted q (a z) (b z) s t) U := by
  have hZ : DifferentiableOn ℂ (fun z=>Z q (a z+b z)) U := by
    intro z hz
    have hn : a z+b z≠1 := by
      intro he; have hh:=congrArg Complex.re he
      simp only [Complex.add_re,Complex.one_re] at hh
      linarith [hab z hz]
    exact ((differentiableAt_riemannZeta hn).mul (GouReciprocalKernel.finiteEuler_diff q _)).comp_differentiableWithinAt z ((ha z hz).add (hb z hz))
  have hB := B_curve_diff hGRH q hU ha hb
    (c:=s) (d:=t) (by intro z hz; rw [Complex.add_re]; linarith [(haR z hz).1])
    (by intro z hz; rw [Complex.add_re]; linarith [(hbR z hz).1])
    (by rw [Complex.add_re]; linarith)
  exact (hZ.mul hB).const_mul _

theorem residual_curve_diff (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q] (hq:1<q)
    {U:Set ℂ} (hU:IsOpen U) {a b:ℂ→ℂ} (ha:DifferentiableOn ℂ a U) (hb:DifferentiableOn ℂ b U)
    (haR:∀z∈U,1/4<(a z).re ∧ (a z).re<3/4)
    (hbR:∀z∈U,1/4<(b z).re ∧ (b z).re<3/4)
    (hab:∀z∈U,1<(a z).re+(b z).re) (s t:ℂ) (hs:1/2<s.re) (ht:1/2<t.re) :
    DifferentiableOn ℂ (fun z=>residual q (a z) (b z) s t) U :=
  (GouParityError.weighted_curve_diff hGRH q hq hU ha hb haR hbR hab s t hs ht).add
    (direct_curve_diff hGRH q hU ha hb haR hbR hab s t hs ht)

theorem direct_disk_bound (hGRH:GouRatioBounds.GRH) {η:ℝ} (hη:0<η) (hη1:η≤1/16) :
    ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ) [NeZero q], ∀ s t:ℂ, s.re=1/2+η → t.re=1/2+η →
      ∀ u v:ℂ, ‖u‖≤η/4 → ‖v‖≤η/4 →
      ‖directWeighted q (s+u) (t+v) s t‖≤K*(1+|s.im|)^3*(1+|t.im|)^3 := by
  obtain ⟨K,hK,hD⟩:=direct_bound hGRH hη
  obtain ⟨M,hM,hW⟩:=GouMellinUniform.doubleMellin_decay
  refine ⟨8*M*K,by positivity,?_⟩
  intro q _ s t hs ht u v hu hv
  have hsu:=GouDiskBounds.shift_geometry hη hη1 hs hu
  have htv:=GouDiskBounds.shift_geometry hη hη1 ht hv
  have hd:=hD q (s+u) (t+v) s t
    (by rw [Complex.add_re]; linarith [hsu.2.1.1,htv.2.1.1])
    (by rw [Complex.add_re,hs,ht]; linarith)
    (by rw [Complex.add_re,ht]; linarith [hsu.2.1.1])
    (by rw [Complex.add_re,hs]; linarith [htv.2.1.1])
  have h1 : 1+|((s+u)+t).im|≤2*(1+|s.im|)*(1+|t.im|) := by
    have hi:|u.im|≤1:=(Complex.abs_im_le_norm u).trans (by linarith)
    simp only [Complex.add_im]
    nlinarith [abs_add_le s.im u.im,abs_add_le (s.im+u.im) t.im,
      abs_nonneg s.im,abs_nonneg t.im,mul_nonneg (abs_nonneg s.im) (abs_nonneg t.im)]
  have h2 : 1+|((t+v)+s).im|≤2*(1+|s.im|)*(1+|t.im|) := by
    have hi:|v.im|≤1:=(Complex.abs_im_le_norm v).trans (by linarith)
    simp only [Complex.add_im]
    nlinarith [abs_add_le t.im v.im,abs_add_le (t.im+v.im) s.im,
      abs_nonneg s.im,abs_nonneg t.im,mul_nonneg (abs_nonneg s.im) (abs_nonneg t.im)]
  have hm:=hW s t (by rw [hs]; linarith) (by rw [hs]; linarith)
    (by rw [ht]; linarith) (by rw [ht]; linarith)
  have hexp : Real.exp (-(Real.pi/3)*(|s.im|+|t.im|))≤1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos,abs_nonneg s.im,abs_nonneg t.im])
  have hm' : ‖doubleMellin s t‖≤M*(1+|s.im|)*(1+|t.im|) :=
    hm.trans (mul_le_of_le_one_right (by positivity) hexp)
  rw [directWeighted,norm_mul,norm_mul]
  calc
    _ ≤ (M*(1+|s.im|)*(1+|t.im|))*2*
        (K*(2*(1+|s.im|)*(1+|t.im|))*(2*(1+|s.im|)*(1+|t.im|))) := by
      apply mul_le_mul (mul_le_mul hm' (GouDelta.parity_bound q) (norm_nonneg _) (by positivity))
        (hd.trans ?_) (norm_nonneg _) (by positivity)
      gcongr
    _ = _ := by ring


def mixedResidual (q:ℕ) [NeZero q] (s t:ℂ) : ℂ :=
  deriv (fun v:ℂ=>deriv (fun u:ℂ=>residual q (s+u) (t+v) s t) 0) 0

theorem mixed_from_disk_bound (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q] (hq:1<q)
    {η C:ℝ} (hη:0<η) (hη1:η≤1/16) (hC:0≤C) (s t:ℂ)
    (hs:s.re=1/2+η) (ht:t.re=1/2+η)
    (hb:∀ u v:ℂ, ‖u‖≤η/4 → ‖v‖≤η/4 → ‖residual q (s+u) (t+v) s t‖≤C) :
    ‖mixedResidual q s t‖≤4*C/(η/4)^2 := by
  apply GouMixedCauchy.mixed_bound (by positivity) hC
  · intro v hv
    have hvn : ‖v‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<η/4).le
    apply residual_curve_diff hGRH q hq isOpen_ball
      ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t+v))
    · intro u hu
      exact (GouDiskBounds.shift_geometry hη hη1 hs (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<η/4).le).1
    · intro u hu
      exact (GouDiskBounds.shift_geometry hη hη1 ht hvn).1
    · intro u hu
      have hun : ‖u‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<η/4).le
      have hsu:=GouDiskBounds.shift_geometry hη hη1 hs hun
      have htv:=GouDiskBounds.shift_geometry hη hη1 ht hvn
      change 1<(s+u).re+(t+v).re
      linarith [hsu.2.1.1,htv.2.1.1]
    · rw [hs]; linarith
    · rw [ht]; linarith
  · intro u hu
    have hun : ‖u‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<η/4).le
    apply residual_curve_diff hGRH q hq isOpen_ball
      (differentiableOn_const (s+u)) ((differentiableOn_const t).add differentiableOn_id)
    · intro v hv
      exact (GouDiskBounds.shift_geometry hη hη1 hs hun).1
    · intro v hv
      exact (GouDiskBounds.shift_geometry hη hη1 ht (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<η/4).le).1
    · intro v hv
      have hvn : ‖v‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<η/4).le
      have hsu:=GouDiskBounds.shift_geometry hη hη1 hs hun
      have htv:=GouDiskBounds.shift_geometry hη hη1 ht hvn
      change 1<(s+u).re+(t+v).re
      linarith [hsu.2.1.1,htv.2.1.1]
    · rw [hs]; linarith
    · rw [ht]; linarith
  · intro u hu v hv
    exact hb u v (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<η/4).le
      (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<η/4).le


theorem mixed_from_RC (hGRH:GouRatioBounds.GRH) {ω:ℝ} (hω:ω≤1/2) (hRC:GouRatiosInput.RC ω) :
    ∃ η₁:ℝ, 0<η₁ ∧ ∀ η:ℝ, 0<η → η<η₁ → ∀ ε:ℝ, 0<ε →
    ∃ C:ℝ, 0<C ∧ ∀ (q:ℕ) [NeZero q], 3≤q → ∀ s t:ℂ,
      s.re=1/2+η → t.re=1/2+η → |s.im|≤5*Real.log (2*(q:ℝ)) → |t.im|≤5*Real.log (2*(q:ℝ)) →
      ‖mixedResidual q s t‖≤C*(q:ℝ)^(1-ω+105*η+ε)*(1+|s.im|)^3*(1+|t.im|)^3 := by
  obtain ⟨η₀,hη₀,Bexp,hB,hin⟩ := hRC
  refine ⟨min η₀ (1/16),lt_min hη₀ (by norm_num),?_⟩
  intro η hη hη1 ε hε
  have hηorig : η<η₀ := lt_of_lt_of_le hη1 (min_le_left _ _)
  have hη16 : η≤1/16 := (lt_of_lt_of_le hη1 (min_le_right _ _)).le
  obtain ⟨C,hC,hDisk⟩ := GouDiskBounds.disk_weighted_bound hGRH hω hB hin hη hηorig hη16 hε
  obtain ⟨K,hK,hDirect⟩ := direct_disk_bound hGRH hη hη16
  refine ⟨64*(C+K)/η^2,by positivity,?_⟩
  intro q _ hq s t hs ht hS hT
  let E : ℝ := (q:ℝ)^(1-ω+105*η+ε)
  have hE : 1≤E := Real.one_le_rpow (by exact_mod_cast (show 1≤q by omega)) (by nlinarith)
  have hExp : (q:ℝ)^(1-ω+10*η*(10+ω)+ε)≤E := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤q by omega))
    nlinarith
  have hpS : (1+|s.im|)^2≤(1+|s.im|)^3 := pow_le_pow_right₀ (by linarith [abs_nonneg s.im]) (by omega)
  have hpT : (1+|t.im|)^2≤(1+|t.im|)^3 := pow_le_pow_right₀ (by linarith [abs_nonneg t.im]) (by omega)
  have hbound : ∀u v:ℂ, ‖u‖≤η/4 → ‖v‖≤η/4 →
      ‖residual q (s+u) (t+v) s t‖≤(C+K)*E*(1+|s.im|)^3*(1+|t.im|)^3 := by
    intro u v hu hv
    have hw:=hDisk q hq s t hs ht hS hT u v hu hv
    have hd:=hDirect q s t hs ht u v hu hv
    have hw' : ‖GouParityError.weightedError q (s+u) (t+v) s t‖≤C*E*(1+|s.im|)^3*(1+|t.im|)^3 := by
      apply hw.trans
      gcongr
    have hd' : ‖directWeighted q (s+u) (t+v) s t‖≤K*E*(1+|s.im|)^3*(1+|t.im|)^3 := by
      apply hd.trans
      have hk:K≤K*E:=le_mul_of_one_le_right hK.le hE
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by positivity)) (by positivity)
    apply (norm_add_le _ _).trans
    change ‖GouParityError.weightedError q (s+u) (t+v) s t‖+‖directWeighted q (s+u) (t+v) s t‖≤_
    linarith
  have hh:=mixed_from_disk_bound hGRH q (by omega) hη hη16
    (by positivity : 0≤(C+K)*E*(1+|s.im|)^3*(1+|t.im|)^3) s t hs ht hbound
  convert hh using 1 <;> dsimp [E] <;> field_simp <;> ring

end
end GouResidual
