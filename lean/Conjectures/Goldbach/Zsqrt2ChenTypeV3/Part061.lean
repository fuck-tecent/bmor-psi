import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part059
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part060
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part048
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part021
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part025
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part044
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
namespace RootTwoDot.HinzMitsuiRealQuadraticStrip
open Complex Set
open HinzVaughan HinzMitsuiAngle HinzMitsuiShifted HinzMitsuiFiniteContinuation
  HinzMitsuiFiniteEuler HinzAbelContinuation HinzFiniteZeroFreeStrip HinzFiniteHolomorphicGrowth
  HinzWeightedDiskData HinzMitsuiFiniteBoundaryComplete HinzMitsuiSiegelTaylor
open scoped Classical

theorem all_finite_mode_strip_siegel {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) :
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

end RootTwoDot.HinzMitsuiRealQuadraticStrip

end

section
namespace RootTwoDot.HinzMitsuiPerronSlope
open Complex Metric Set Filter
open HinzWeightedDiskData HinzFiniteSlope HinzGoldenSlope HinzVaughan HinzAbelContinuation
  HinzMitsuiAngle HinzMitsuiShifted HinzMitsuiFiniteContinuation
  HinzMitsuiFiniteEuler HinzFiniteZeroFreeStrip HinzFiniteHolomorphicGrowth
  HinzMitsuiRealQuadraticStrip HinzPrincipalComplexSlope
open scoped Classical Topology

theorem actual_finite_perron_slope {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) :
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

end RootTwoDot.HinzMitsuiPerronSlope

end

section
namespace RootTwoDot.HinzMitsuiPerronSlope
open Complex HinzWeightedDiskData HinzFiniteHolomorphicGrowth HinzPrincipalComplexSlope
  HinzGoldenSlope HinzMitsuiRealQuadraticStrip HinzMitsuiUnweightedSector

noncomputable def commonDiskScale (r s : ℝ) : ℝ :=
  max (1400*(1+2*Real.pi)) (4*(340+25*|idealDensity r s|))

noncomputable def modeSize (m t y : ℝ) : ℝ := m*(4+|t|)*(4+|y|)

theorem commonDiskScale_ge_one (r s : ℝ) : 1≤commonDiskScale r s := by
  unfold commonDiskScale
  exact (show (1:ℝ)≤1400*(1+2*Real.pi) by linarith [Real.pi_pos]).trans (le_max_left _ _)

theorem modeSize_ge_one {m t y : ℝ} (hm : 1≤m) : 1≤modeSize m t y := by
  unfold modeSize
  have htt : (1:ℝ)≤4+|t| := by linarith [abs_nonneg t]
  have hyy : (1:ℝ)≤4+|y| := by linarith [abs_nonneg y]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm htt) hyy

theorem majorant_modeSize {r s m t y u v : ℝ}
    (hm : 1≤m) (hu : |u|≤2*|t|) (hv : |v|≤2*|y|) :
    majorant (growth m u) v ≤ commonDiskScale r s * (modeSize m t y)^2 := by
  let p := 1+2*Real.pi
  let A := 4+|t|
  let B := 4+|y|
  have hp : 0<p := by unfold p; positivity
  have hA : 1≤A := by unfold A; linarith [abs_nonneg t]
  have hB : 1≤B := by unfold B; linarith [abs_nonneg y]
  have hg₁ : m^2+34*m≤35*m^2 := by nlinarith [mul_le_mul_of_nonneg_left hm (show 0≤m by linarith)]
  have hg₂ : 1+2*Real.pi*|u|≤2*p*A := by
    unfold p A
    have h := mul_le_mul_of_nonneg_left hu (show 0≤2*Real.pi by positivity)
    have hπ : 0≤Real.pi*|t| := by positivity
    linarith [Real.pi_pos]
  have hV : 4+|v|≤2*B := by unfold B; linarith
  have hG : growth m u≤(35*m^2)*(2*p*A) := by
    unfold growth
    exact mul_le_mul hg₁ hg₂ (by positivity) (by positivity)
  have hs : 1≤A*B := one_le_mul_of_one_le_of_one_le hA hB
  have hM : 0≤(35*m^2)*(2*p*A) := by
    have hA₀ : 0≤A := by linarith
    positivity
  calc
    _ ≤ 10*((35*m^2)*(2*p*A))*(2*B) := by
      unfold majorant
      exact mul_le_mul (mul_le_mul_of_nonneg_left hG (by norm_num)) hV (by positivity)
        (by positivity)
    _ = 1400*p*m^2*(A*B) := by ring
    _ ≤ 1400*p*m^2*(A*B)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hs (show 0≤A*B by linarith)]
    _ = (1400*p)*(modeSize m t y)^2 := by unfold modeSize A B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_max_left (1400*p) (4*(340+25*|idealDensity r s|))) (sq_nonneg (modeSize m t y))

theorem principal_modeSize {r s m t y v : ℝ} (hm : 1≤m) (hv : |v|≤2*|y|) :
    principalDiskBound r s v ≤ commonDiskScale r s*(modeSize m t y)^2 := by
  let A := 4+|t|
  let B := 4+|y|
  have hA : 1≤A := by unfold A; linarith [abs_nonneg t]
  have hB : 1≤B := by unfold B; linarith [abs_nonneg y]
  have hV : 4+|v|≤2*B := by unfold B; linarith
  have hM : B≤modeSize m t y := by
    have hh := one_le_mul_of_one_le_of_one_le hm hA
    exact le_mul_of_one_le_left (by linarith) hh
  calc
    _ ≤ (340+25*|idealDensity r s|)*(2*B)^2 := by
      unfold principalDiskBound
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hV _) (by positivity)
    _ = (4*(340+25*|idealDensity r s|))*B^2 := by ring
    _ ≤ _ := mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by linarith) hM _)
      (sq_nonneg _) (by positivity [commonDiskScale_ge_one r s])

noncomputable def commonLog (r s m t y : ℝ) : ℝ :=
  Real.log (commonDiskScale r s)+2*Real.log (modeSize m t y)+
    (∑' p : PS,(N p)^(-2:ℝ))+1

theorem commonLog_ge_one {r s m t y : ℝ} (hm : 1≤m) : 1≤commonLog r s m t y := by
  have h := Real.log_nonneg (commonDiskScale_ge_one r s)
  have hh := Real.log_nonneg (modeSize_ge_one (t:=t) (y:=y) hm)
  have hS : 0≤(∑' p : PS,(N p)^(-2:ℝ)) :=
    tsum_nonneg (fun p=>Real.rpow_nonneg (by linarith [N_ge_two p]) _)
  unfold commonLog
  linarith

theorem raw_log_of_disk_envelope {r s m t y A : ℝ} (hm : 1≤m) (hA : 0<A)
    (hB : A≤commonDiskScale r s*(modeSize m t y)^2) :
    Real.log A + (∑' p : PS,(N p)^(-2:ℝ))+1 ≤ commonLog r s m t y := by
  have h := Real.log_le_log hA hB
  have hp := zero_lt_one.trans_le (modeSize_ge_one (t:=t) (y:=y) hm)
  rw [Real.log_mul (zero_lt_one.trans_le (commonDiskScale_ge_one r s)).ne'
    (pow_pos hp 2).ne',Real.log_pow] at h
  unfold commonLog
  simpa using (add_le_add_right (add_le_add_right h (∑' p : PS,(N p)^(-2:ℝ))) (1:ℝ))

theorem error_log_envelope {r s m t y u v : ℝ} (hm : 1≤m) (hu : |u|≤2*|t|) (hv : |v|≤2*|y|) :
    error (growth m u) v≤HinzHorizontalZeroBound.diskConstant * commonLog r s m t y := by
  unfold error
  exact mul_le_mul_of_nonneg_left (raw_log_of_disk_envelope hm
    (zero_lt_one.trans_le (majorant_ge_one (growth_ge_one hm)))
    (majorant_modeSize hm hu hv)) HinzHorizontalZeroBound.diskConstant_pos.le

theorem principalError_log_envelope {r s m t y v : ℝ} (hm : 1≤m) (hv : |v|≤2*|y|) :
    principalError r s v≤HinzHorizontalZeroBound.diskConstant * commonLog r s m t y := by
  unfold principalError
  exact mul_le_mul_of_nonneg_left (raw_log_of_disk_envelope hm
    (zero_lt_one.trans_le (principalDiskBound_ge_one r s v))
    (principal_modeSize hm hv)) HinzHorizontalZeroBound.diskConstant_pos.le



theorem allModeError_log_envelope {r s C m t y : ℝ} (hC : 0≤C) (hm : 1≤m) :
    allModeError r s C m t y≤
      1+3*C+9*HinzHorizontalZeroBound.diskConstant*commonLog r s m t y := by
  let B := HinzHorizontalZeroBound.diskConstant*commonLog r s m t y
  have hB : 0≤B := mul_nonneg HinzHorizontalZeroBound.diskConstant_pos.le
    (zero_le_one.trans (commonLog_ge_one hm))
  have ht : |t|≤2*|t| := by linarith [abs_nonneg t]
  have hy : |y|≤2*|y| := by linarith [abs_nonneg y]
  have ht2 : |2*t|≤2*|t| := by simp [abs_mul]
  have hy2 : |2*y|≤2*|y| := by simp [abs_mul]
  have ht0 : |(0:ℝ)|≤2*|t| := by simp
  have hy0 : |(0:ℝ)|≤2*|y| := by simp
  unfold allModeError
  apply max_le
  · unfold finiteModeError
    have h1 : error (growth m t) y≤B := error_log_envelope hm ht hy
    have h2 : error (growth m (2*t)) (2*y)≤B := error_log_envelope hm ht2 hy2
    rw [show 9*HinzHorizontalZeroBound.diskConstant*commonLog r s m t y=9*B by unfold B; ring]
    linarith
  · unfold realModeError
    have h1 : error (growth m 0) 0≤B := error_log_envelope hm ht0 hy0
    have h2 : error (growth m 0) y≤B := error_log_envelope hm ht0 hy
    have h3 : principalError r s 0≤B := principalError_log_envelope hm hy0
    have h4 : principalError r s (2*y)≤B := principalError_log_envelope hm hy2
    rw [show 9*HinzHorizontalZeroBound.diskConstant*commonLog r s m t y=9*B by unfold B; ring]
    linarith

end RootTwoDot.HinzMitsuiPerronSlope

end

section
namespace RootTwoDot.HinzMitsuiPerronSlope
open Complex Real Filter Asymptotics
open HinzWeightedDiskData HinzFiniteHolomorphicGrowth HinzPrincipalComplexSlope
  HinzGoldenSlope HinzMitsuiRealQuadraticStrip HinzVaughan HinzMitsuiAngle HinzMitsuiShifted
  HinzMitsuiFiniteContinuation HinzAbelContinuation
open scoped Topology

set_option maxHeartbeats 1200000 in
noncomputable def polylogEnvelopeConstant (r s B : ℝ) : ℝ :=
  Real.log (commonDiskScale r s)+(∑' p : PS,(N p)^(-2:ℝ))+1+
    2*(Real.log 35+4*B+1)

set_option maxHeartbeats 1200000 in
theorem polylogEnvelopeConstant_pos (r s : ℝ) {B : ℝ} (hB : 0≤B) :
    0<polylogEnvelopeConstant r s B := by
  have h := Real.log_nonneg (commonDiskScale_ge_one r s)
  have h' : 0≤Real.log 35 := Real.log_nonneg (by norm_num)
  have hS : 0≤(∑' p : PS,(N p)^(-2:ℝ)) :=
    tsum_nonneg (fun p=>Real.rpow_nonneg (by linarith [N_ge_two p]) _)
  unfold polylogEnvelopeConstant
  linarith




set_option maxHeartbeats 1200000 in
theorem commonLog_polylog_cutoff {r s B L m t : ℝ}
    (hB : 0≤B) (hL : 1≤L) (hm : 1≤m) (hm' : m≤L^B) (ht : |t|≤L^B) :
    commonLog r s m t (Real.exp (Real.sqrt L)+2)≤
      polylogEnvelopeConstant r s B*Real.sqrt L := by
  let S := Real.sqrt L
  let T := Real.exp S
  have hS : 1≤S := Real.one_le_sqrt.mpr hL
  have hS0 : 0<S := by linarith
  have hT : 1≤T := Real.one_le_exp (by linarith)
  have hL0 : 0<L := by linarith
  have hLB : 1≤L^B := Real.one_le_rpow hL hB
  have ht' : 4+|t|≤5*L^B := by linarith
  have hT' : 4+|(T+2)|≤7*T := by rw [abs_of_nonneg (by linarith)]; linarith
  have hs : modeSize m t (T+2)≤35*L^(2*B)*T := by
    unfold modeSize
    have h := mul_le_mul (mul_le_mul hm' ht' (by positivity) (by positivity)) hT'
      (by positivity) (by positivity)
    have hh : (L^B*(5*L^B))*(7*T)=35*L^(2*B)*T := by
      rw [show 2*B=B+B by ring,Real.rpow_add hL0]
      ring
    exact h.trans_eq hh
  have hLog := Real.log_le_log (zero_lt_one.trans_le (modeSize_ge_one (t:=t) (y:=T+2) hm)) hs
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_mul (by norm_num : (35:ℝ)≠0)
    (Real.rpow_pos_of_pos hL0 _).ne',Real.log_rpow hL0,show Real.log T=S by exact Real.log_exp _] at hLog
  have hlogL : Real.log L≤2*S := by
    have h := Real.log_le_rpow_div hL0.le (by norm_num : (0:ℝ)<1/2)
    rw [←Real.sqrt_eq_rpow] at h
    nlinarith
  have hLog' : Real.log (modeSize m t (T+2)) ≤ (Real.log 35+4*B+1)*S := by
    have h := mul_le_mul_of_nonneg_left hlogL (by positivity : 0≤2*B)
    have h35 : 0≤Real.log 35 := Real.log_nonneg (by norm_num)
    have hh := le_mul_of_one_le_right h35 hS
    nlinarith only [hLog,h,hh]
  let A := Real.log (commonDiskScale r s)+(∑' p : PS,(N p)^(-2:ℝ))+1
  have hA : 0≤A := by
    unfold A
    have h := Real.log_nonneg (commonDiskScale_ge_one r s)
    have hS' : 0≤(∑' p : PS,(N p)^(-2:ℝ)) :=
      tsum_nonneg (fun p=>Real.rpow_nonneg (by linarith [N_ge_two p]) _)
    linarith
  unfold commonLog polylogEnvelopeConstant
  have hh := le_mul_of_one_le_right hA hS
  unfold A at hh
  change Real.log (commonDiskScale r s)+2*Real.log (modeSize m t (T+2))+
    (∑' p : PS,(N p)^(-2:ℝ))+1 ≤ _
  nlinarith only [hLog',hh]



set_option maxHeartbeats 1200000 in
theorem polylog_siegel_margin {B L m ε : ℝ} (_hB : 0≤B) (hL : 1≤L) (hm : 1≤m)
    (hm' : m≤L^B) (hε : 0<ε) (hε' : B*ε≤1/2) :
    (Real.sqrt L)⁻¹≤m^(-ε) := by
  have hm0 : 0<m := zero_lt_one.trans_le hm
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have hS : 0<Real.sqrt L := Real.sqrt_pos.mpr hL0
  have hp : m^ε≤Real.sqrt L := calc
    _ ≤ (L^B)^ε := Real.rpow_le_rpow hm0.le hm' hε.le
    _ = L^(B*ε) := (Real.rpow_mul hL0.le _ _).symm
    _ ≤ _ := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hL hε'
  rw [Real.rpow_neg hm0.le]
  exact (inv_le_inv₀ hS (Real.rpow_pos_of_pos hm0 ε)).mpr hp




set_option maxHeartbeats 1200000 in
theorem actual_finite_perron_polylog {r s B : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hB : 0≤B) :
    ∃ k K : ℝ, 0<k ∧ 0<K ∧
      ∀ (L : ℝ), 1≤L → ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
        (Nat.card (GI⧸Q):ℝ)≤L^B →
        ∀ (ψ : MulChar (GI⧸Q) ℂ), ψ≠1 →
        ∀ t : ℝ, |t|≤L^B → ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 →
        ∀ x y : ℝ, 1-k/Real.sqrt L≤x → x≤1+1/L → |y|≤Real.exp (Real.sqrt L) →
          ‖logDeriv (continued (twistedCoeff ht hn hr ψ t)) ((x:ℂ)+I*(y:ℂ))‖≤K*L := by
  obtain ⟨C,δ,hC,hδ,hSlope⟩ := actual_finite_perron_slope ht hn hr
  let ε := (2*(B+1))⁻¹
  have hε : 0<ε := by unfold ε; positivity
  have hε' : B*ε≤1/2 := by
    unfold ε
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    ring_nf
    linarith
  obtain ⟨c,hc,hS⟩ := hSlope ε hε
  let P := polylogEnvelopeConstant r s B
  have hP : 0<P := polylogEnvelopeConstant_pos r s hB
  let A := 1+3*C+9*HinzHorizontalZeroBound.diskConstant*P
  have hA : 0<A := by unfold A; positivity [HinzHorizontalZeroBound.diskConstant_pos]
  let k := min (1/8:ℝ) (min (δ/(2*A)) (c/4))
  have hk : 0<k := lt_min (by norm_num) (lt_min (div_pos hδ (by positivity)) (by positivity))
  have hks : k≤1/8 := min_le_left _ _
  have hkδ : k≤δ/(2*A) := (min_le_right _ _).trans (min_le_left _ _)
  have hkc : k≤c/4 := (min_le_right _ _).trans (min_le_right _ _)
  let J := Real.log (14/13:ℝ)
  have hJ : 0<J := Real.log_pos (by norm_num)
  let K := (2000+(14+k⁻¹)/J)*P
  have hK : 0<K := by unfold K; positivity
  refine ⟨k,K,hk,hK,?_⟩
  intro L hL Q _ hQ hm' ψ hψ t ht₁ hCompat x y hx hx' hy
  let m : ℝ := Nat.card (GI⧸Q)
  have hm : 1≤m := by
    change (1:ℝ)≤(Nat.card (GI⧸Q):ℝ)
    exact_mod_cast (show 1≤Nat.card (GI⧸Q) from Nat.card_pos)
  let S := Real.sqrt L
  let T := Real.exp S
  let η := k/S
  have hS1 : 1≤S := Real.one_le_sqrt.mpr hL
  have hSp : 0<S := by linarith
  have hT : 0≤T := Real.exp_nonneg _
  have hη : 0<η := div_pos hk hSp
  have hηs : η≤1/8 := (div_le_self hk.le hS1).trans hks
  have hηS : η*S=k := div_mul_cancel₀ _ hSp.ne'
  have hx2 : x≤2 := hx'.trans (by linarith [div_le_self (show (0:ℝ)≤1 by norm_num) hL])
  have hlog : commonLog r s m t (T+2)≤P*S := commonLog_polylog_cutoff hB hL hm hm' ht₁
  have hEr : allModeError r s C m t (T+2)≤A*S := by
    refine (allModeError_log_envelope hC.le hm).trans ?_
    have hh := mul_le_mul_of_nonneg_left hlog
      (show 0≤9*HinzHorizontalZeroBound.diskConstant by positivity [HinzHorizontalZeroBound.diskConstant_pos])
    have hh' := le_mul_of_one_le_right (show 0≤1+3*C by linarith) hS1
    unfold A
    nlinarith only [hh,hh']
  have hEpos : 0<allModeError r s C m t (T+2) :=
    zero_lt_one.trans_le (allModeError_ge_one hC.le hm)
  have hWidth : 2*η≤δ/allModeError r s C m t (T+2) := by
    apply (le_div_iff₀ hEpos).mpr
    calc
      _ ≤ 2*η*(A*S) := mul_le_mul_of_nonneg_left hEr (by positivity)
      _ = k*(2*A) := by
        rw [← hηS]
        ring
      _ ≤ _ := (le_div_iff₀ (by positivity)).mp hkδ
  have hExc : 2*η<c*m^(-ε) := by
    have hh := polylog_siegel_margin hB hL hm hm' hε hε'
    calc
      _ = (2*k)*S⁻¹ := by unfold η; ring
      _ < c*S⁻¹ := mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hSp)
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hc.le
  have hslope := hS Q hQ ψ hψ t hCompat T η hT hη hηs hWidth (Or.inr (Or.inr hExc))
    x y hx hx2 hy
  have hLg : Real.log (majorant (growth m t) T)+(∑' p : PS,(N p)^(-2:ℝ))+1≤P*S := by
    have ht2 : |t|≤2*|t| := by linarith [abs_nonneg t]
    have hT2 : |T|≤2*|T+2| := by rw [abs_of_nonneg hT,abs_of_nonneg (by linarith)]; linarith
    exact (raw_log_of_disk_envelope hm
      (zero_lt_one.trans_le (majorant_ge_one (growth_ge_one hm)))
      (majorant_modeSize hm ht2 hT2)).trans hlog
  have hSc : slopeConstant η≤(2000+(14+k⁻¹)/J)*S := by
    unfold slopeConstant
    change 2000+(14+η⁻¹)/J≤_
    rw [show η⁻¹=S*k⁻¹ by unfold η; rw [inv_div,div_eq_mul_inv]]
    have h1 : 2000≤2000*S := by linarith
    have h2 : 14+S*k⁻¹≤(14+k⁻¹)*S := by nlinarith only [hS1]
    have h3 := div_le_div_of_nonneg_right h2 hJ.le
    calc
      _ ≤ 2000*S+((14+k⁻¹)*S)/J := add_le_add h1 h3
      _ = _ := by ring
  have hLp : 0≤Real.log (majorant (growth m t) T)+(∑' p : PS,(N p)^(-2:ℝ))+1 := by
    have h := Real.log_nonneg (majorant_ge_one (y:=T) (growth_ge_one (t:=t) hm))
    have hh : 0≤(∑' p : PS,(N p)^(-2:ℝ)) :=
      tsum_nonneg (fun p=>Real.rpow_nonneg (by linarith [N_ge_two p]) _)
    linarith
  refine hslope.trans ((mul_le_mul hSc hLg hLp
    (by have h := inv_nonneg.mpr hk.le; positivity)).trans_eq ?_)
  unfold K
  have hp : S*S=L := Real.mul_self_sqrt (zero_le_one.trans hL)
  nlinarith only [congrArg (fun z : ℝ=>((2000+(14+k⁻¹)/J)*P)*z) hp]


set_option maxHeartbeats 1200000 in
theorem polylog_stretched_exp_tends_zero (B : ℝ) {a : ℝ} (ha : 0<a) :
    Tendsto (fun X : ℝ=> (Real.log X)^B * Real.exp (-a*Real.sqrt (Real.log X))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*B) a ha).comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
  have hLX := Real.log_pos hX
  change (Real.sqrt (Real.log X))^(2*B)*Real.exp (-a*Real.sqrt (Real.log X)) = _
  rw [Real.rpow_mul (Real.sqrt_nonneg _),show ((Real.sqrt (Real.log X))^(2:ℝ))=Real.log X by
    rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.sq_sqrt hLX.le]]



set_option maxHeartbeats 1200000 in
theorem polylog_stretched_exp_absorb (B C : ℝ) {a b : ℝ} (hab : b<a) :
    ∀ᶠ X : ℝ in atTop,
      C*(Real.log X)^B*Real.exp (-a*Real.sqrt (Real.log X)) ≤
        Real.exp (-b*Real.sqrt (Real.log X)) := by
  have h := (polylog_stretched_exp_tends_zero B (sub_pos.mpr hab)).const_mul C
  simp only [mul_zero] at h
  filter_upwards [h.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with X hX
  have hX' : C*((Real.log X)^B*Real.exp (-(a-b)*Real.sqrt (Real.log X)))<1 := hX
  have he : Real.exp (-a*Real.sqrt (Real.log X)) =
      Real.exp (-(a-b)*Real.sqrt (Real.log X))*Real.exp (-b*Real.sqrt (Real.log X)) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [he]
  have hh := mul_le_mul_of_nonneg_right hX'.le (Real.exp_nonneg (-b*Real.sqrt (Real.log X)))
  convert hh using 1 <;> ring

end RootTwoDot.HinzMitsuiPerronSlope

end
