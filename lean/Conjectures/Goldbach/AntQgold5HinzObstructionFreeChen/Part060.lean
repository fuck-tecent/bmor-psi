import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part048
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part059
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part044
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part033

section
namespace GoldbachDot.HinzMitsuiRealQuadraticStrip
open Complex Set
open HinzVaughan HinzMitsuiAngle HinzMitsuiShifted HinzMitsuiFiniteContinuation
  HinzMitsuiFiniteEuler HinzAbelContinuation HinzFiniteZeroFreeStrip HinzFiniteHolomorphicGrowth
  HinzWeightedDiskData HinzMitsuiFiniteBoundaryComplete HinzMitsuiSiegelTaylor
open scoped Classical

noncomputable def finiteModeError (C m t y : ℝ) : ℝ :=
  1+3*C+4*error (growth m t) y+error (growth m (2*t)) (2*y)

theorem finiteModeError_ge_one {C m t y : ℝ} (hC : 0≤C) (hm : 1≤m) :
    1≤finiteModeError C m t y := by
  unfold finiteModeError
  linarith [error_nonneg (y:=y) (growth_ge_one (t:=t) hm),
    error_nonneg (y:=2*y) (growth_ge_one (t:=2*t) hm)]

noncomputable def allModeError (r s C m t y : ℝ) : ℝ :=
  max (finiteModeError C m t y) (realModeError r s C m y)

theorem allModeError_ge_one {r s C m t y : ℝ} (hC : 0≤C) (hm : 1≤m) :
    1≤allModeError r s C m t y :=
  (finiteModeError_ge_one hC hm).trans (le_max_left _ _)

 



theorem all_finite_mode_strip_siegel {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧
      ∀ ε : ℝ, 0<ε → ∃ c : ℝ, 0<c ∧
      ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
        ∀ (ψ : MulChar (GI⧸Q) ℂ), ψ≠1 →
        ∀ t : ℝ, ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 →
          ∀ β y : ℝ, 1-δ/allModeError r s C (Nat.card (GI⧸Q)) t y≤β →
            (ψ^2≠1 ∨ t≠0 ∨ y≠0 ∨ 1-c*(Nat.card (GI⧸Q):ℝ)^(-ε)<β) →
            continued (twistedCoeff ht hn hr ψ t) ((β:ℂ)+I*(y:ℂ))≠0 := by
  obtain ⟨C₁,δ₁,hC₁,hδ₁,hN⟩ := finite_mode_strip ht hn hr
  obtain ⟨C₂,δ₂,hC₂,hδ₂,hR⟩ := quadratic_complex_strip ht hn hr
  let C := C₁+C₂
  let δ := min δ₁ δ₂
  have hC : 0<C := add_pos hC₁ hC₂
  have hδ : 0<δ := lt_min hδ₁ hδ₂
  refine ⟨C,δ,hC,hδ,?_⟩
  intro ε hε
  obtain ⟨c₀,hc₀,hS⟩ := golden_real_siegel_zero_separation ht hn hr hε
  let c := min c₀ (1/4)
  have hc : 0<c := lt_min hc₀ (by norm_num)
  have hc' : c≤1/4 := min_le_right _ _
  have hch : c≤c₀ := min_le_left _ _
  refine ⟨c,hc,?_⟩
  intro Q _ hQ ψ hψ t hcompat β y hβ hcnd
  let m : ℝ := Nat.card (GI⧸Q)
  have hm : 1≤m := by
    change (1:ℝ)≤(Nat.card (GI⧸Q):ℝ)
    exact_mod_cast (show 1≤Nat.card (GI⧸Q) from Nat.card_pos)
  let M := allModeError r s C m t y
  have hM : 1≤M := allModeError_ge_one hC.le hm
  have hMp : 0<M := zero_lt_one.trans_le hM
  by_cases hBranch : ψ^2≠1 ∨ t≠0
  · have hM₁ : finiteModeError C₁ m t y≤M := by
      refine le_trans ?_ (le_max_left _ _)
      unfold finiteModeError C
      linarith
    have hd : δ/M≤δ₁/finiteModeError C₁ m t y :=
      (div_le_div_of_nonneg_right (min_le_left _ _) hMp.le).trans
        (div_le_div_of_nonneg_left hδ₁.le (zero_lt_one.trans_le (finiteModeError_ge_one hC₁.le hm)) hM₁)
    exact hN Q hQ ψ hψ t hcompat hBranch y β (by unfold finiteModeError at hd; linarith only [hd,hβ])
  · have hs : ψ^2=1 := by by_contra h; exact hBranch (Or.inl h)
    have ht₀ : t=0 := by by_contra h; exact hBranch (Or.inr h)
    subst t
    have hψp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))=1 := by simpa [wave] using hcompat
    by_cases hy : y≠0
    · have hMR : realModeError r s C₂ m y≤M := by
        refine le_trans ?_ (le_max_right _ _)
        unfold realModeError C
        linarith
      have hd : δ/M≤δ₂/realModeError r s C₂ m y :=
        (div_le_div_of_nonneg_right (min_le_right _ _) hMp.le).trans
          (div_le_div_of_nonneg_left hδ₂.le (zero_lt_one.trans_le (realModeError_ge_one hC₂.le hm)) hMR)
      exact hR Q ψ hψ hs hψp β y hy (by linarith only [hd,hβ])
    · have hy₀ : y=0 := not_ne_iff.mp hy
      subst y
      have hβ' : 1-c*m^(-ε)<β := by simpa [hs] using hcnd
      have hm₀ : 0≤m^(-ε) := by positivity
      have hm₁ : m^(-ε)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hm (by linarith)
      have hβ₀ : (1/2:ℝ)<β := by linarith [mul_le_of_le_one_right hc.le hm₁]
      by_cases hβl : β<1
      · intro hzero
        simp only [ofReal_zero,mul_zero,add_zero] at hzero
        have hh := hS Q hQ ψ hψ hs hψp β hβ₀ hβl hzero
        linarith [mul_le_mul_of_nonneg_right hch hm₀]
      · have hβr : 1≤β := le_of_not_gt hβl
        rcases hβr.eq_or_lt with hβe | hβg
        · subst β
          simpa only [ofReal_one,ofReal_zero,mul_zero,add_zero] using
            quadratic_abel_nonzero_at_one ht hn hr Q ψ hψ hs hψp
        · let w := twistedIdeal ht hn hr ψ 0
          let E := finiteData ht hn hr Q ψ hψ hcompat
          have hz : 1<((β:ℂ)+I*(0:ℂ)).re := by simpa using hβg
          have hl := HinzFiniteSlope.weight_euler_lower ht hn hr w (twistedIdeal_mul ht hn hr ψ hcompat)
            (twistedIdeal_one ht hn hr ψ hcompat) (by simp [w,twistedIdeal])
            (twistedIdeal_norm_le ht hn hr ψ) hz
          intro hzero
          exact (norm_pos_iff.mp ((Real.exp_pos _).trans_le hl))
            ((E.agrees _ hz).symm.trans hzero)

end GoldbachDot.HinzMitsuiRealQuadraticStrip

end

section
namespace GoldbachDot.HinzMitsuiPerronSlope
open Complex Metric Set Filter
open HinzWeightedDiskData HinzFiniteSlope HinzGoldenSlope
open scoped Classical Topology

 


theorem weighted_logderiv_on_band {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (w : Ideal HinzVaughan.GI→ℂ) (hm : ∀ I J, w (I*J)=w I*w J)
    (h1 : w ⊤=1) (h0 : w ⊥=0) (hw : ∀ I, ‖w I‖≤1)
    {D : ℝ} (E : Data w D) {T η x y : ℝ} (hη : 0<η) (hη' : η≤1/8)
    (hx : 1-η≤x) (hx' : x≤2) (hy : |y|≤T)
    (hband : ∀ u : ℂ, |u.im|≤T+2 → 1-2*η≤u.re → E.F u≠0) :
    ‖logDeriv E.F ((x:ℂ)+I*(y:ℂ))‖ ≤
      slopeConstant η*(Real.log (majorant D y)+(∑' p : PS,(N p)^(-2:ℝ))+1) := by
  let f := disk E.F y
  let X : ℂ := ((x-2:ℝ):ℂ)
  let z := (x:ℂ)+I*(y:ℂ)
  have hX : ‖X‖≤9/8 := by
    unfold X
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hx')]
    linarith
  have heq : X+(2+I*(y:ℂ))=z := by unfold X z; push_cast; ring
  have hZ : (1:ℝ)/2<z.re := by
    dsimp [z]
    simp only [Complex.add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,zero_mul,one_mul,sub_zero,add_zero]
    linarith
  have hXnz : f X≠0 := by
    change E.F (X+(2+I*(y:ℂ)))≠0
    rw [heq]
    apply hband
    · simp only [z,Complex.add_im,ofReal_im,mul_im,I_re,I_im,ofReal_re,zero_mul,one_mul,zero_add]
      linarith
    · simp only [z,Complex.add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,zero_mul,one_mul,sub_zero,add_zero]
      linarith
  have hgap (a : ℂ) (ha : a∈ball (0:ℂ) (13/10)) (haz : f a=0) : η≤‖X-a‖ := by
    let u := a+(2+I*(y:ℂ))
    have haN := mem_ball_zero_iff.mp ha
    have him : |u.im|≤T+2 := by
      have hu : u.im=a.im+y := by simp [u,mul_im]
      rw [hu]
      exact (abs_add_le _ _).trans (by linarith [Complex.abs_im_le_norm a])
    have hre : u.re<1-2*η := by
      by_contra! h
      exact hband u him h haz
    have hu : u.re=a.re+2 := by simp [u,mul_re]
    have hRe : η≤(X-a).re := by
      dsimp [X]
      linarith
    exact hRe.trans (Complex.re_le_norm _)
  have hnorm : Real.exp (-(∑' p : PS,(N p)^(-2:ℝ)))≤‖f 0‖ := by
    rw [show f 0=idealL w (0+(2+I*(y:ℂ))) from disk_right_agrees E y (by norm_num),zero_add]
    simpa [Complex.mul_re] using
      weight_euler_lower ht hn hr w hm h1 h0 hw (z:=2+I*(y:ℂ)) (by norm_num [Complex.mul_re])
  have h0' : f 0≠0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hnorm)
  have hB := majorant_ge_one (y:=y) E.Dpos
  have hSl := disk_logderiv_abs hB hη (disk_analytic E y)
    (fun w hw=>disk_bound E y hw) h0' hX hXnz hgap
  have hlog : Real.log (majorant D y / ‖f 0‖)≤
      Real.log (majorant D y)+(∑' p : PS,(N p)^(-2:ℝ)) := by
    rw [Real.log_div (zero_lt_one.trans_le hB).ne' (norm_ne_zero_iff.mpr h0')]
    have hh := Real.log_le_log (Real.exp_pos _) hnorm
    rw [Real.log_exp] at hh
    linarith
  have hdf := E.holomorphic.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show z∈{u : ℂ | (1:ℝ)/2<u.re} from hZ))
  have hshift : logDeriv f X=logDeriv E.F z := by
    let α := fun a : ℂ=>a+(2+I*(y:ℂ))
    have cal : α X=z := heq
    have hA : HasDerivAt α 1 X := (hasDerivAt_id _).add_const _
    change logDeriv (E.F ∘ α) X=_
    rw [logDeriv_comp (by simpa only [cal] using hdf) hA.differentiableAt,cal,hA.deriv,mul_one]
  rw [hshift] at hSl
  exact hSl.trans (mul_le_mul_of_nonneg_left (by linarith) (slopeConstant_pos hη).le)

end GoldbachDot.HinzMitsuiPerronSlope

end

section
namespace GoldbachDot.HinzMitsuiPerronSlope
open Complex Metric Set Filter
open HinzWeightedDiskData HinzFiniteSlope HinzGoldenSlope HinzVaughan HinzAbelContinuation
  HinzMitsuiAngle HinzMitsuiShifted HinzMitsuiFiniteContinuation
  HinzMitsuiFiniteEuler HinzFiniteZeroFreeStrip HinzFiniteHolomorphicGrowth
  HinzMitsuiRealQuadraticStrip HinzPrincipalComplexSlope
open scoped Classical Topology

theorem majorant_mono_height {D y H : ℝ} (hD : 1≤D) (hH : 0≤H) (hy : |y|≤H) :
    majorant D y≤majorant D H := by
  unfold majorant
  rw [abs_of_nonneg hH]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem error_mono_height {D y H : ℝ} (hD : 1≤D) (hH : 0≤H) (hy : |y|≤H) :
    error D y≤error D H := by
  unfold error
  have h := Real.log_le_log (zero_lt_one.trans_le (majorant_ge_one (y:=y) hD))
    (majorant_mono_height hD hH hy)
  exact mul_le_mul_of_nonneg_left (by linarith) HinzHorizontalZeroBound.diskConstant_pos.le

theorem principalError_mono_height (r s : ℝ) {y H : ℝ} (hH : 0≤H) (hy : |y|≤H) :
    principalError r s y≤principalError r s H := by
  have hD : principalDiskBound r s y≤principalDiskBound r s H := by
    unfold principalDiskBound
    rw [abs_of_nonneg hH]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  unfold principalError
  have h := Real.log_le_log (zero_lt_one.trans_le (principalDiskBound_ge_one r s y)) hD
  exact mul_le_mul_of_nonneg_left (by linarith) HinzHorizontalZeroBound.diskConstant_pos.le

theorem allModeError_mono_height {r s C m t y H : ℝ} (hm : 1≤m) (hH : 0≤H) (hy : |y|≤H) :
    allModeError r s C m t y≤allModeError r s C m t H := by
  have hy2 : |2*y|≤2*H := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith
  have hH2 : 0≤2*H := by linarith
  unfold allModeError
  apply max_le_max
  · unfold finiteModeError
    linarith [error_mono_height (growth_ge_one (t:=t) hm) hH hy,
      error_mono_height (growth_ge_one (t:=2*t) hm) hH2 hy2]
  · unfold realModeError
    linarith [error_mono_height (growth_ge_one (t:=0) hm) hH hy,
      principalError_mono_height r s hH2 hy2]

 



theorem actual_finite_perron_slope {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧
      ∀ ε : ℝ, 0<ε → ∃ c : ℝ, 0<c ∧
      ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
        ∀ (ψ : MulChar (GI⧸Q) ℂ), ψ≠1 →
        ∀ t : ℝ, ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 →
          ∀ T η : ℝ, 0≤T → 0<η → η≤1/8 →
            2*η≤δ/allModeError r s C (Nat.card (GI⧸Q)) t (T+2) →
            (ψ^2≠1 ∨ t≠0 ∨ 2*η<c*(Nat.card (GI⧸Q):ℝ)^(-ε)) →
            ∀ x y : ℝ, 1-η≤x → x≤2 → |y|≤T →
            ‖logDeriv (continued (twistedCoeff ht hn hr ψ t)) ((x:ℂ)+I*(y:ℂ))‖≤
              slopeConstant η*(Real.log (majorant (growth (Nat.card (GI⧸Q)) t) T)+
                (∑' p : PS,(N p)^(-2:ℝ))+1) := by
  obtain ⟨C,δ,hC,hδ,hStrip⟩ := all_finite_mode_strip_siegel ht hn hr
  refine ⟨C,δ,hC,hδ,?_⟩
  intro ε hε
  obtain ⟨c,hc,hBand⟩ := hStrip ε hε
  refine ⟨c,hc,?_⟩
  intro Q _ hQ ψ hψ t hcompat T η hT hη hη' hWidth hExc x y hx hx' hy
  let m : ℝ := Nat.card (GI⧸Q)
  have hm : 1≤m := by
    change (1:ℝ)≤(Nat.card (GI⧸Q):ℝ)
    exact_mod_cast (show 1≤Nat.card (GI⧸Q) from Nat.card_pos)
  let w := twistedIdeal ht hn hr ψ t
  let E := finiteData ht hn hr Q ψ hψ hcompat
  have hB (u : ℂ) (hu : |u.im|≤T+2) (huRe : 1-2*η≤u.re) : E.F u≠0 := by
    have hErr := allModeError_mono_height (r:=r) (s:=s) (C:=C) (t:=t) hm (by linarith : 0≤T+2) hu
    have hEpos : 0<allModeError r s C m t u.im := zero_lt_one.trans_le (allModeError_ge_one hC.le hm)
    have hWidth' := hWidth.trans (div_le_div_of_nonneg_left hδ.le hEpos hErr)
    have hLeft : 1-δ/allModeError r s C m t u.im≤u.re := by linarith
    have hE : ψ^2≠1 ∨ t≠0 ∨ u.im≠0 ∨ 1-c*m^(-ε)<u.re := by
      rcases hExc with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
    have hh := hBand Q hQ ψ hψ t hcompat u.re u.im hLeft hE
    rw [show ((u.re:ℝ):ℂ)+I*((u.im:ℝ):ℂ)=u by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]] at hh
    exact hh
  have hh := weighted_logderiv_on_band ht hn hr w (twistedIdeal_mul ht hn hr ψ hcompat)
    (twistedIdeal_one ht hn hr ψ hcompat) (by simp [w,twistedIdeal])
    (twistedIdeal_norm_le ht hn hr ψ) E hη hη' hx hx' hy hB
  have hg : 1≤growth m t := growth_ge_one hm
  have hmaj := majorant_mono_height hg hT hy
  have hlog := Real.log_le_log (zero_lt_one.trans_le (majorant_ge_one (y:=y) hg)) hmaj
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith) (slopeConstant_pos hη).le)

end GoldbachDot.HinzMitsuiPerronSlope

end

section
namespace GoldbachDot.HinzPerronUnsmoothing
open Complex Set Filter MeasureTheory HinzRieszPerronKernel
open scoped Classical BigOperators

noncomputable def unscaled (a : ℕ→ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Icc 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n

noncomputable def dirichletPrefix (a : ℕ→ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Icc 0 ⌊x⌋₊,a n

theorem unscaled_eq_riesz {a : ℕ→ℂ} (ha0 : a 0=0) {x : ℝ} (hx : 0<x) :
    unscaled a x=(x:ℂ)*(∑' n : ℕ,a n*rieszCut ((n:ℝ)/x)) := by
  rw [tsum_eq_sum (s:=Finset.Icc 0 ⌊x⌋₊)]
  · rw [unscaled,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn=>?_ )
    by_cases h : n=0
    · subst n
      simp [ha0]
    · have hn0 : (0:ℝ)<n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
      have hNx := (Nat.le_floor_iff hx.le).mp (Finset.mem_Icc.mp hn).2
      rw [rieszCut,indicator_of_mem (show (n:ℝ)/x∈Ioc 0 1 from ⟨div_pos hn0 hx,(div_le_one hx).mpr hNx⟩),ofReal_div,
        ofReal_natCast,ofReal_sub,ofReal_natCast]
      field_simp [Complex.ofReal_ne_zero.mpr hx.ne'] <;> ring
  · intro n hn
    have h : ¬(n:ℝ)≤x := fun he => hn (Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Nat.le_floor_iff hx.le).mpr he⟩)
    have hh : ¬(n:ℝ)/x≤1 := fun he=>h ((div_le_one hx).mp he)
    simp [rieszCut,hh]

theorem unscaled_diff_exact {a : ℕ→ℂ} {x h : ℝ} (hx : 0≤x) (hh : 0<h) :
    unscaled a (x+h)-unscaled a x =
      (h:ℂ)*dirichletPrefix a x+∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n := by
  have hle := Nat.floor_mono (show x≤x+h by linarith)
  have he : Finset.Icc 0 ⌊x+h⌋₊ = Finset.Icc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊ := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_Ioc,Finset.mem_union]
    omega
  have hdis : Disjoint (Finset.Icc 0 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) := by
    refine Finset.disjoint_left.mpr (fun _ h1 h2 => ?_)
    exact (not_lt_of_ge (Finset.mem_Icc.mp h1).2) (Finset.mem_Ioc.mp h2).1
  unfold unscaled dirichletPrefix
  rw [he,Finset.sum_union hdis,add_sub_right_comm,←Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun n hn=>?_ )
  simp only [ofReal_sub,ofReal_add,ofReal_natCast]
  ring

 

theorem coeff_prefix_bound_of_unscaled {a : ℕ→ℂ} {x h C : ℝ}
    (hx : 0≤x) (hh : 0<h) (hC : 0≤C)
    (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤C) :
    ‖dirichletPrefix a x‖≤(‖unscaled a (x+h)‖+‖unscaled a x‖)/h+(h+1)*C := by
  let E := ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n
  have hE : ‖E‖≤h*(h+1)*C := by
    have hrow (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
        ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖≤h*C := by
      have hn_hi := (Nat.le_floor_iff (show 0≤x+h by linarith)).mp (Finset.mem_Ioc.mp hn).2
      have hn_lo : x<n := by
        by_contra! hb
        exact (not_lt_of_ge ((Nat.le_floor_iff hx).mpr hb)) (Finset.mem_Ioc.mp hn).1
      rw [norm_mul,Complex.norm_of_nonneg (sub_nonneg.mpr hn_hi)]
      exact mul_le_mul (by linarith) (ha n hn) (norm_nonneg _) hh.le
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hrow)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ioc]
    have hfloor : (⌊x+h⌋₊:ℝ)≤x+h := Nat.floor_le (by linarith)
    have hxfl := Nat.lt_floor_add_one x
    have hn : ⌊x⌋₊ ≤ ⌊x+h⌋₊ := Nat.floor_mono (by linarith)
    rw [Nat.cast_sub hn]
    exact (mul_le_mul_of_nonneg_right (show (⌊x+h⌋₊:ℝ)-⌊x⌋₊≤h+1 by linarith)
      (mul_nonneg hh.le hC)).trans_eq (by ring)
  have hi := unscaled_diff_exact (a:=a) hx hh
  change unscaled a (x+h)-unscaled a x = (h:ℂ)*dirichletPrefix a x+E at hi
  have he : (h:ℂ)*dirichletPrefix a x = unscaled a (x+h)-unscaled a x-E := by rw [hi]; ring
  have hnorm : h*‖dirichletPrefix a x‖≤‖unscaled a (x+h)‖+‖unscaled a x‖+h*(h+1)*C := by
    calc
      _ = ‖(h:ℂ)*dirichletPrefix a x‖ := by rw [norm_mul,Complex.norm_of_nonneg hh.le]
      _ = ‖unscaled a (x+h)-unscaled a x-E‖ := by rw [he]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) hE)
  have hm : ‖dirichletPrefix a x‖ ≤
      (‖unscaled a (x+h)‖+‖unscaled a x‖+h*(h+1)*C)/h :=
    (le_div_iff₀ hh).mpr (by simpa [mul_comm] using hnorm)
  refine hm.trans_eq ?_
  field_simp [hh.ne'] <;> ring

end GoldbachDot.HinzPerronUnsmoothing

end

section
namespace GoldbachDot.HinzPerronTwistedCoeff
open Complex Set Filter
open HinzGoldenEuler HinzGoldenSlope HinzGoldenEulerBoundary HinzEulerDerivative HinzEulerPrimePowers
open HinzDirichletGrouping HinzPrincipalMangoldt HinzAngularMangoldt HinzAngularIdealPNT
open HinzFiniteSlope HinzPrimePsiBridge HinzVaughan HinzDivisorMoment HinzMitsuiShifted HinzMitsuiAngle
open HinzAbelContinuation HinzMitsuiFiniteContinuation HinzDivisorEnergy HinzSwitch
open scoped Classical NumberField Topology
noncomputable section
local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (1 : ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

def primeWeightFrom (w : Ideal GI→ℂ) (p : PS) : ℂ := w (toGoldenIdeals p.asIdeal)

def weightMangoldt (w : Ideal GI→ℂ) : ℕ→ℂ :=
  HinzAngularMangoldt.twistedCoeff (primeWeightFrom w)

theorem weightMangoldt_zero (w : Ideal GI→ℂ) : weightMangoldt w 0=0 := by
  letI : IsEmpty {j : PP // ppNorm j=0} := ⟨fun j=>ppNorm_ne_zero j.1 j.2⟩
  simp [weightMangoldt,HinzAngularMangoldt.twistedCoeff]

theorem weightMangoldt_dom {w : Ideal GI→ℂ} (hw : ∀ I,‖w I‖≤1) (n : ℕ) :
    ‖weightMangoldt w n‖≤mangoldtCoeff n := twistedCoeff_le (fun p=>hw _) n

theorem weightMangoldt_LSeries {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (w : Ideal GI→ℂ) (hm : ∀ I J,w (I*J)=w I*w J)
    (h1 : w ⊤=1) (h0 : w ⊥=0) (hw : ∀ I,‖w I‖≤1) {z : ℂ} (hz : 1<z.re) :
    -logDeriv (idealL w) z = LSeries (weightMangoldt w) z := by
  let v := primeWeightFrom w
  have hv p : ‖v p‖≤1 := hw _
  have he : logDeriv (idealL w) z =
      logDeriv (fun s => exp (∑' p : PS, localLog (N p) (v p) s)) z := by
    have hopen : IsOpen {u : ℂ | 1<u.re} := isOpen_lt continuous_const Complex.continuous_re
    apply Filter.EventuallyEq.eq_of_nhds
    apply logDeriv_congr_nhds
    filter_upwards [hopen.mem_nhds (show z∈{u : ℂ | 1<u.re} from hz)] with u hu
    exact weight_logEuler_eq ht hn hr w hm h1 h0 hw hu
  rw [he,negative_logDeriv_eq_prime_powers N v N_ge_two hv (N_summable ht hn hr) hz]
  simp_rw [twist_powerTerm]
  have hs : Summable (fun j : PP => ‖twistWeight v j*(ppNorm j:ℂ)^(-z)‖) := by
    simpa only [twist_powerTerm] using powerTerm_summable_sigma N v N_ge_two hv
      (N_summable ht hn hr) hz
  exact group_tsum_eq_LSeries ppNorm (twistWeight v) ppNorm_ne_zero z hs

theorem actual_finite_mangoldt_LSeries {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ≠1)
    (hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1) {z : ℂ} (hz : 1<z.re) :
    -logDeriv (continued (HinzMitsuiFiniteContinuation.twistedCoeff ht hn hr ψ t)) z =
      LSeries (weightMangoldt (twistedIdeal ht hn hr ψ t)) z := by
  let w := twistedIdeal ht hn hr ψ t
  have hmul := HinzMitsuiShifted.twistedIdeal_mul ht hn hr ψ hp
  have h1 := HinzMitsuiFiniteEuler.twistedIdeal_one ht hn hr ψ hp
  have h0 : w ⊥=0 := by simp [w,twistedIdeal]
  have hb := HinzMitsuiFiniteEuler.twistedIdeal_norm_le ht hn hr ψ (t:=t)
  have he : logDeriv (continued (HinzMitsuiFiniteContinuation.twistedCoeff ht hn hr ψ t)) z =
      logDeriv (idealL w) z := by
    apply Filter.EventuallyEq.eq_of_nhds
    apply logDeriv_congr_nhds
    have hopen : IsOpen {u : ℂ | 1<u.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show z∈{u : ℂ | 1<u.re} from hz)] with u hu
    obtain ⟨_, hs⟩ := HinzMitsuiFiniteEuler.weightedTransport w hmul h1 h0 hb u hu
    rw [finite_angular_agrees ht hn hr Q ψ hψ t hu,idealL,
      HinzMitsuiFiniteEuler.weightedCoeff_tsum w h0 u hs]
    rfl
  rw [he]
  exact weightMangoldt_LSeries ht hn hr w hmul h1 h0 hb hz

def weightedIdeal (w : Ideal GI→ℂ) (q : Id) : ℂ := (lambdaI q:ℂ)*w q

theorem weight_pow (w : Ideal GI→ℂ) (hm : ∀ I J,w (I*J)=w I*w J) (h1 : w ⊤=1)
    (q : Id) (m : ℕ) : w (q^m) = (w q)^m := by
  induction m with
  | zero => simp [h1]
  | succ m ih => rw [pow_succ,hm,ih,pow_succ]

theorem weightMangoldt_normFiber (w : Ideal GI→ℂ) (hm : ∀ I J,w (I*J)=w I*w J) (h1 : w ⊤=1) (n : ℕ) :
    weightMangoldt w n = ∑ q∈bounded (n:ℝ) with idealNatNorm q=n, weightedIdeal w q := by
  let I := (bounded (n:ℝ)).filter (fun q=>idealNatNorm q=n)
  let J := normPrimePowerIdeals n
  let e : {j : PP // ppNorm j=n} ≃ {q : Id // q∈J} := primePowerFiberEquiv n
  have hJ (j : {j : PP // ppNorm j=n}) : weightedIdeal w (e j).val = twistWeight (primeWeightFrom w) j.val := by
    change weightedIdeal w (goldenPrimePower j.val) = _
    rw [weightedIdeal,goldenPrimePower_weight,twistWeight,goldenPrimePower,weight_pow w hm h1]
    rfl
  have hF : (∑' j : {j : PP // ppNorm j=n}, twistWeight (primeWeightFrom w) j.val) = ∑ q∈J,weightedIdeal w q := by
    calc
      _ = ∑' j : {j : PP // ppNorm j=n},weightedIdeal w (e j).val := tsum_congr (fun j=>(hJ j).symm)
      _ = ∑' q : {q : Id // q∈J},weightedIdeal w q.val := e.tsum_eq (fun q : {q : Id // q∈J} => weightedIdeal w q.val)
      _ = _ := by rw [tsum_fintype]; exact Finset.sum_attach J (weightedIdeal w)
  have hS : J⊆I := by
    intro q hq
    obtain ⟨hB,hN,_⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hB,hN⟩
  change (∑' j : {j : PP // ppNorm j=n}, twistWeight (primeWeightFrom w) j.val) = ∑ q∈I,weightedIdeal w q
  rw [hF]
  refine Finset.sum_subset hS (fun q hq hnot => ?_)
  have hq' := Finset.mem_filter.mp hq
  have hN : ¬∃ p:Id, Prime p ∧ ∃ j:ℕ, q=p^(j+1) := fun h => hnot
    (Finset.mem_filter.mpr ⟨hq'.1,hq'.2,h⟩)
  simp [weightedIdeal,lambdaI,hN]

 

theorem weightMangoldt_prefix_eq (w : Ideal GI→ℂ) (hm : ∀ I J,w (I*J)=w I*w J) (h1 : w ⊤=1) {x : ℝ} (hx : 0≤x) :
    (∑ n∈Finset.Icc 0 ⌊x⌋₊,weightMangoldt w n) = ∑ q ∈ bounded x,weightedIdeal w q := by
  let I := bounded x
  let T := Finset.Icc 0 ⌊x⌋₊
  have hmap (q : Id) (hq : q∈I) : idealNatNorm q∈T := by
    apply Finset.mem_Icc.mpr
    refine ⟨Nat.zero_le _,(Nat.le_floor_iff hx).mpr ?_⟩
    exact (mem_bounded hx).mp hq |>.2
  have hf (n : ℕ) (hn : n∈T) :
      (bounded (n:ℝ)).filter (fun q=>idealNatNorm q=n) = I.filter (fun q=>idealNatNorm q=n) := by
    ext q
    rw [Finset.mem_filter,Finset.mem_filter,mem_bounded (Nat.cast_nonneg n),mem_bounded hx]
    constructor
    · rintro ⟨⟨h₀,hN⟩,he⟩
      exact ⟨⟨h₀,hN.trans ((Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hn).2)⟩,he⟩
    · rintro ⟨⟨h₀,hN⟩,he⟩
      refine ⟨⟨h₀,?_⟩,he⟩
      change (idealNatNorm q:ℝ)≤n
      rw [he]
  change (∑ n∈T,weightMangoldt w n) = ∑ q∈I,weightedIdeal w q
  calc
    _ = ∑ n∈T,∑ q∈I with idealNatNorm q=n,weightedIdeal w q := by
      refine Finset.sum_congr rfl (fun n hn=>?_); rw [weightMangoldt_normFiber w hm h1,hf n hn]
    _ = _ := Finset.sum_fiberwise_of_maps_to hmap _


end
end GoldbachDot.HinzPerronTwistedCoeff

end
