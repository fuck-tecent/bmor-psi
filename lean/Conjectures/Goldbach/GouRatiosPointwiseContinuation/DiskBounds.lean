import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ContinuedPair
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ParityError
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MixedCauchy
open scoped Topology Classical
open Complex Set Metric
open GouMainAnalytic GouRatiosInput GouParityError
namespace GouDiskBounds
noncomputable section

theorem shift_geometry {η:ℝ} (hη:0<η) (hη1:η≤1/16) {s u:ℂ} (hs:s.re=1/2+η) (hu:‖u‖≤η/4) :
    (1/4<(s+u).re ∧ (s+u).re<3/4) ∧
    (1/2+3*η/4≤(s+u).re ∧ (s+u).re≤1/2+5*η/4) ∧
    |(s+u).re-1/2|≤5*η/4 ∧ |(s+u).im-s.im|≤1 := by
  have hur : |u.re|≤η/4 := (Complex.abs_re_le_norm u).trans hu
  have hui : |u.im|≤η/4 := (Complex.abs_im_le_norm u).trans hu
  have hur' := abs_le.mp hur
  simp only [Complex.add_re,Complex.add_im,hs,add_sub_cancel_left]
  refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,?_,by linarith⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem shifted_height {q:ℕ} (hq:3≤q) {η:ℝ} (hη:η≤1/16) {s u:ℂ}
    (hs:|s.im|≤5*Real.log (2*(q:ℝ))) (hu:‖u‖≤η/4) :
    |(s+u).im|≤10*Real.log (2*(q:ℝ)) := by
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  have hlog : 1≤Real.log (2*(q:ℝ)) := by
    have hh:=Real.log_le_log (Real.exp_pos 1) (show Real.exp 1≤2*(q:ℝ) by linarith [Real.exp_one_lt_three])
    simpa only [Real.log_exp] using hh
  rw [Complex.add_im]
  have hui := (Complex.abs_im_le_norm u).trans hu
  linarith [abs_add_le s.im u.im]

theorem disk_weighted_bound (hGRH:GouRatioBounds.GRH) {ω η₀ Bexp:ℝ} (hω:ω≤1/2) (hB:0≤Bexp)
    (hin:∀ η:ℝ, 0<η → η<η₀ → ∀ ε:ℝ, 0<ε → ∃ C:ℝ, 0<C ∧
      ∀ (q:ℕ) [NeZero q], 1<q → ∀ a b s t:ℂ, box q η a b s t → ∃ V:ℂ,
        mainValue q a b s t V ∧ ‖GouParityRecovery.ratio q a b s t-V‖≤
        C*(q:ℝ)^(1-ω+ε)*(1+max (max |a.im| |b.im|) (max |s.im| |t.im|))^Bexp)
    {η ε:ℝ} (hη:0<η) (hη₀:η<η₀) (hη1:η≤1/16) (hε:0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ (q:ℕ) [NeZero q], 3≤q → ∀ s t:ℂ,
      s.re=1/2+η → t.re=1/2+η → |s.im|≤5*Real.log (2*(q:ℝ)) → |t.im|≤5*Real.log (2*(q:ℝ)) →
      ∀ u v:ℂ, ‖u‖≤η/4 → ‖v‖≤η/4 →
      ‖weightedError q (s+u) (t+v) s t‖≤
        C*(q:ℝ)^(1-ω+10*η*(10+ω)+ε)*(1+|s.im|)^2*(1+|t.im|)^2 := by
  obtain ⟨C,hC,hPair⟩ := GouContinuedPair.continued_pair hGRH hω hB hin hη hη₀ (by linarith) hε
  obtain ⟨K,hK,hW⟩ := GouParityError.weighted_bound η hη
  refine ⟨K*C,by positivity,?_⟩
  intro q _ hq s t hs ht hS hT u v hu hv
  have hδ : 0<5*η/4 := by positivity
  have hδ1 : 5*η/4≤1/8 := by linarith
  have hsu:=shift_geometry hη hη1 hs hu
  have htv:=shift_geometry hη hη1 ht hv
  have hA:=shifted_height hq hη1 hS hu
  have hB':=shifted_height hq hη1 hT hv
  have hlog : 0≤Real.log (2*(q:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1≤2*q by omega))
  have hS' : |s.im|≤10*Real.log (2*(q:ℝ)) := by linarith
  have hT' : |t.im|≤10*Real.log (2*(q:ℝ)) := by linarith
  have hsum : 5*η/4≤|(s+u).re+(t+v).re-1| := by
    apply le_trans _ (le_abs_self _)
    linarith [hsu.2.1.1,htv.2.1.1]
  have he := hPair q hq (5*η/4) hδ hδ1 (s+u) (t+v) s t hsu.2.2.1 htv.2.2.1 hsum hs ht hA hB' hS' hT'
  have har : |(1-(t+v)).re-1/2|≤5*η/4 := by
    simp only [Complex.sub_re,Complex.one_re]
    have hh : 1-(t+v).re-1/2= -((t+v).re-1/2) := by ring
    rw [hh,abs_neg]
    exact htv.2.2.1
  have hbr : |(1-(s+u)).re-1/2|≤5*η/4 := by
    simp only [Complex.sub_re,Complex.one_re]
    have hh : 1-(s+u).re-1/2= -((s+u).re-1/2) := by ring
    rw [hh,abs_neg]
    exact hsu.2.2.1
  have hsumr : 5*η/4≤|(1-(t+v)).re+(1-(s+u)).re-1| := by
    simp only [Complex.sub_re,Complex.one_re]
    have hh : (1-(t+v).re)+(1-(s+u).re)-1= -((s+u).re+(t+v).re-1) := by ring
    rw [hh,abs_neg]
    exact hsum
  have harI : |(1-(t+v)).im|≤10*Real.log (2*(q:ℝ)) := by simpa only [Complex.sub_im,Complex.one_im,zero_sub,abs_neg] using hB'
  have hbrI : |(1-(s+u)).im|≤10*Real.log (2*(q:ℝ)) := by simpa only [Complex.sub_im,Complex.one_im,zero_sub,abs_neg] using hA
  have her := hPair q hq (5*η/4) hδ hδ1 (1-(t+v)) (1-(s+u)) s t har hbr hsumr hs ht harI hbrI hS' hT'
  have hexp : 1-ω+8*(5*η/4)*(10+ω)+ε=1-ω+10*η*(10+ω)+ε := by ring
  rw [hexp] at he her
  have hh := hW q (s+u) (t+v) s t
    (by linarith [hsu.1.1]) (by linarith [hsu.1.2]) (by linarith [htv.1.1]) (by linarith [htv.1.2])
    (by rw [hs]; linarith) (by rw [hs]; linarith) (by rw [ht]; linarith) (by rw [ht]; linarith)
    (by linarith [hsu.2.1.1,htv.2.1.1]) (by linarith [hsu.2.1.2,htv.2.1.2])
    hsu.2.2.2 htv.2.2.2 (C*(q:ℝ)^(1-ω+10*η*(10+ω)+ε)) (by positivity) he her
  convert hh using 1 <;> ring


def mixedError (q:ℕ) [NeZero q] (s t:ℂ) : ℂ :=
  deriv (fun v:ℂ=>deriv (fun u:ℂ=>weightedError q (s+u) (t+v) s t) 0) 0

theorem mixed_from_disk_bound (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q] (hq:1<q)
    {η C:ℝ} (hη:0<η) (hη1:η≤1/16) (hC:0≤C) (s t:ℂ)
    (hs:s.re=1/2+η) (ht:t.re=1/2+η)
    (hb:∀ u v:ℂ, ‖u‖≤η/4 → ‖v‖≤η/4 → ‖weightedError q (s+u) (t+v) s t‖≤C) :
    ‖mixedError q s t‖≤4*C/(η/4)^2 := by
  apply GouMixedCauchy.mixed_bound (by positivity) hC
  · intro v hv
    have hvn : ‖v‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<η/4).le
    apply weighted_curve_diff hGRH q hq isOpen_ball
      ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t+v))
    · intro u hu
      exact (shift_geometry hη hη1 hs (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<η/4).le).1
    · intro u hu
      exact (shift_geometry hη hη1 ht hvn).1
    · intro u hu
      have hun : ‖u‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<η/4).le
      have hsu:=shift_geometry hη hη1 hs hun
      have htv:=shift_geometry hη hη1 ht hvn
      change 1<(s+u).re+(t+v).re
      linarith [hsu.2.1.1,htv.2.1.1]
    · rw [hs]; linarith
    · rw [ht]; linarith
  · intro u hu
    have hun : ‖u‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<η/4).le
    apply weighted_curve_diff hGRH q hq isOpen_ball
      (differentiableOn_const (s+u)) ((differentiableOn_const t).add differentiableOn_id)
    · intro v hv
      exact (shift_geometry hη hη1 hs hun).1
    · intro v hv
      exact (shift_geometry hη hη1 ht (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<η/4).le).1
    · intro v hv
      have hvn : ‖v‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<η/4).le
      have hsu:=shift_geometry hη hη1 hs hun
      have htv:=shift_geometry hη hη1 ht hvn
      change 1<(s+u).re+(t+v).re
      linarith [hsu.2.1.1,htv.2.1.1]
    · rw [hs]; linarith
    · rw [ht]; linarith
  · intro u hu v hv
    exact hb u v (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<η/4).le
      (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<η/4).le


theorem mixed_from_RC (hGRH:GouRatioBounds.GRH) {ω:ℝ} (hω:ω≤1/2) (hRC:RC ω) :
    ∃ η₁:ℝ, 0<η₁ ∧ ∀ η:ℝ, 0<η → η<η₁ → ∀ ε:ℝ, 0<ε →
    ∃ C:ℝ, 0<C ∧ ∀ (q:ℕ) [NeZero q], 3≤q → ∀ s t:ℂ,
      s.re=1/2+η → t.re=1/2+η → |s.im|≤5*Real.log (2*(q:ℝ)) → |t.im|≤5*Real.log (2*(q:ℝ)) →
      ‖mixedError q s t‖≤C*(q:ℝ)^(1-ω+105*η+ε)*(1+|s.im|)^2*(1+|t.im|)^2 := by
  obtain ⟨η₀,hη₀,B,hB,hin⟩ := hRC
  refine ⟨min η₀ (1/16),lt_min hη₀ (by norm_num),?_⟩
  intro η hη hη1 ε hε
  have hηorig : η<η₀ := lt_of_lt_of_le hη1 (min_le_left _ _)
  have hη16 : η≤1/16 := (lt_of_lt_of_le hη1 (min_le_right _ _)).le
  obtain ⟨C,hC,hDisk⟩ := disk_weighted_bound hGRH hω hB hin hη hηorig hη16 hε
  refine ⟨64*C/η^2,by positivity,?_⟩
  intro q _ hq s t hs ht hS hT
  have hb:=mixed_from_disk_bound hGRH q (by omega) hη hη16
    (by positivity : 0≤C*(q:ℝ)^(1-ω+10*η*(10+ω)+ε)*(1+|s.im|)^2*(1+|t.im|)^2)
    s t hs ht (hDisk q hq s t hs ht hS hT)
  apply hb.trans
  calc
    _ = (64*C/η^2)*(q:ℝ)^(1-ω+10*η*(10+ω)+ε)*(1+|s.im|)^2*(1+|t.im|)^2 := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤q by omega))
      nlinarith

end
end GouDiskBounds
