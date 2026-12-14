import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part061
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part047
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
namespace GoldbachDot.HinzMitsuiPerronSlope
open Complex Set Filter
open HinzWeightedDiskData HinzFiniteSlope HinzGoldenSlope HinzVaughan HinzAbelContinuation
  HinzMitsuiAngle HinzMitsuiShifted HinzMitsuiFiniteContinuation HinzMitsuiFiniteEuler
  HinzFiniteZeroFreeStrip HinzFiniteHolomorphicGrowth HinzFiniteDeletionGrowth
  HinzMitsuiAngularContinuation HinzMitsuiPrincipalDeletion HinzWeightedStrip
  HinzMitsuiRealQuadraticStrip
open scoped Classical Topology

 

noncomputable def removedPrincipalData {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI⧸Q)] (hQ : Q≠⊥) (k : ℤ) (hk : k≠0)
    (hp : (1 : MulChar (GI⧸Q) ℂ) (Ideal.Quotient.mk Q (periodUnit:GI))*wave k 1=1) :
    Data (twistedIdeal ht hn hr (1 : MulChar (GI⧸Q) ℂ) k)
      (growth (Nat.card (GI⧸Q)) k) where
  F := removedAngular ht hn hr k Q
  holomorphic := removed_holomorphic ht hn hr k Q
  agrees z hz := by
    let w := twistedIdeal ht hn hr (1 : MulChar (GI⧸Q) ℂ) k
    have h0 : w ⊥=0 := by simp [w,twistedIdeal]
    have hS := (weightedTransport w (twistedIdeal_mul ht hn hr _ hp)
      (twistedIdeal_one ht hn hr _ hp) h0 (twistedIdeal_norm_le ht hn hr _) z hz).2
    rw [removed_principal_agrees ht hn hr hk rfl Q hQ hp z hz,idealL,
      weightedCoeff_tsum w h0 z hS]
    rfl
  growth z hz := by
    let m : ℝ := Nat.card (GI⧸Q)
    have hm : 1≤m := by
      change (1:ℝ)≤(Nat.card (GI⧸Q):ℝ)
      exact_mod_cast (show 1≤Nat.card (GI⧸Q) from Nat.card_pos)
    have h := removedAngular_bound ht hn hr k hQ hz
    have hg : growthConstant r s k=17*(1+2*Real.pi*|(k:ℝ)|) := by
      simp [growthConstant,HinzMitsuiNormGrouping.modeDensity,hk]
    rw [hg] at h
    refine h.trans ?_
    have hnz : 0<z.re-1/2 := by linarith
    have hp' : 0≤1+2*Real.pi*|(k:ℝ)| := by positivity
    have hm' : 17*m≤m^2+34*m := by nlinarith
    change ‖z‖*(17*(1+2*Real.pi*|(k:ℝ)|)/(z.re-1/2))*m ≤ ‖z‖*(growth m k/(z.re-1/2))
    calc
      _ = ‖z‖*((17*m*(1+2*Real.pi*|(k:ℝ)|))/(z.re-1/2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm' hp') hnz.le) (norm_nonneg _)
  Dpos := growth_ge_one (by exact_mod_cast (Nat.card_pos (α:=GI⧸Q)))

theorem principal_angular_perron_slope {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧ ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
      ∀ (k : ℤ), k≠0 →
        (1 : MulChar (GI⧸Q) ℂ) (Ideal.Quotient.mk Q (periodUnit:GI))*wave k 1=1 →
        ∀ T η : ℝ, 0≤T → 0<η → η≤1/8 →
          2*η≤δ/allModeError r s C (Nat.card (GI⧸Q)) k (T+2) →
          ∀ x y : ℝ, 1-η≤x → x≤2 → |y|≤T →
            ‖logDeriv (removedAngular ht hn hr k Q) ((x:ℂ)+I*(y:ℂ))‖≤
              slopeConstant η*(Real.log (majorant (growth (Nat.card (GI⧸Q)) k) T)+
                (∑' p : HinzGoldenSlope.PS,(N p)^(-2:ℝ))+1) := by
  obtain ⟨C,δ,hC,hδ,hStrip⟩ := weighted_zero_free_strip ht hn hr
  refine ⟨C,δ,hC,hδ,?_⟩
  intro Q _ hQ k hk hp T η hT hη hη' hWidth x y hx hx' hy
  let m : ℝ := Nat.card (GI⧸Q)
  have hm : 1≤m := by
    change (1:ℝ)≤(Nat.card (GI⧸Q):ℝ)
    exact_mod_cast (show 1≤Nat.card (GI⧸Q) from Nat.card_pos)
  let w := twistedIdeal ht hn hr (1 : MulChar (GI⧸Q) ℂ) k
  let E := removedPrincipalData ht hn hr Q hQ k hk hp
  have hmW := twistedIdeal_mul ht hn hr (1 : MulChar (GI⧸Q) ℂ) hp
  have h1 := twistedIdeal_one ht hn hr (1 : MulChar (GI⧸Q) ℂ) hp
  have h0 : w ⊥=0 := by simp [w,twistedIdeal]
  have hw := twistedIdeal_norm_le ht hn hr (1 : MulChar (GI⧸Q) ℂ) (t:=(k:ℝ))
  have hkR : (k:ℝ)≠0 := by exact_mod_cast hk
  obtain ⟨E₂⟩ := squareData_exists ht hn hr Q hQ (1 : MulChar (GI⧸Q) ℂ) hp (Or.inr hkR)
  have hB (u : ℂ) (hu : |u.im|≤T+2) (huRe : 1-2*η≤u.re) : E.F u≠0 := by
    have hErr := allModeError_mono_height (r:=r) (s:=s) (C:=C) (t:=(k:ℝ))
      hm (by linarith : 0≤T+2) hu
    have hPos : 0<finiteModeError C m k u.im :=
      zero_lt_one.trans_le (finiteModeError_ge_one hC.le hm)
    have hSmall : finiteModeError C m k u.im≤allModeError r s C m k (T+2) :=
      (le_max_left _ _).trans hErr
    have hWidth' := hWidth.trans (div_le_div_of_nonneg_left hδ.le hPos hSmall)
    have hLeft : 1-δ/(1+3*C+4*error (growth m k) u.im+
        error (growth m (2*(k:ℝ))) (2*u.im))≤u.re := by
      unfold finiteModeError at hWidth'
      linarith
    have hh := hStrip w hmW h1 h0 hw E E₂ u.im u.re hLeft
    rw [show ((u.re:ℝ):ℂ)+I*((u.im:ℝ):ℂ)=u by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]] at hh
    exact hh
  have hh := weighted_logderiv_on_band ht hn hr w hmW h1 h0 hw E hη hη' hx hx' hy hB
  have hmaj := majorant_mono_height (growth_ge_one (t:=(k:ℝ)) hm) hT hy
  have hlog := Real.log_le_log (zero_lt_one.trans_le (majorant_ge_one
    (y:=y) (growth_ge_one (t:=(k:ℝ)) hm))) hmaj
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith) (slopeConstant_pos hη).le)

end GoldbachDot.HinzMitsuiPerronSlope

end

section
namespace GoldbachDot.HinzMitsuiPerronSlope
open Complex Metric Set Filter
open HinzWeightedDiskData HinzFiniteSlope HinzGoldenSlope HinzVaughan HinzAbelContinuation
  HinzMitsuiAngle HinzMitsuiShifted HinzMitsuiFiniteContinuation
  HinzMitsuiFiniteEuler HinzFiniteZeroFreeStrip HinzFiniteHolomorphicGrowth
  HinzMitsuiRealQuadraticStrip HinzPrincipalComplexSlope
open HinzMitsuiPrincipalDeletion HinzWeightedStrip
open scoped Classical Topology

theorem logDeriv_differentiableAt_of_halfplane {f : ℂ→ℂ} {z : ℂ}
    (hF : DifferentiableOn ℂ f {u : ℂ | (1/2:ℝ)<u.re}) (hz : (1/2:ℝ)<z.re)
    (h0 : f z≠0) : DifferentiableAt ℂ (logDeriv f) z := by
  have hU : IsOpen {u : ℂ | (1/2:ℝ)<u.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticAt ℂ f z := hF.analyticOnNhd hU z hz
  exact hA.deriv.differentiableAt.div hA.differentiableAt h0

theorem actual_finite_perron_band {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧
      ∀ ε : ℝ, 0<ε → ∃ c : ℝ, 0<c ∧
      ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
        ∀ (ψ : MulChar (GI⧸Q) ℂ), ψ≠1 →
        ∀ t : ℝ, ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 →
          ∀ T η : ℝ, 0≤T → 0<η → η≤1/8 →
            2*η≤δ/allModeError r s C (Nat.card (GI⧸Q)) t (T+2) →
            (ψ^2≠1 ∨ t≠0 ∨ 2*η<c*(Nat.card (GI⧸Q):ℝ)^(-ε)) →
            ∀ x y : ℝ, 1-η≤x → x≤2 → |y|≤T →
            continued (twistedCoeff ht hn hr ψ t) ((x:ℂ)+I*(y:ℂ))≠0 ∧
            ‖logDeriv (continued (twistedCoeff ht hn hr ψ t)) ((x:ℂ)+I*(y:ℂ))‖≤
              slopeConstant η*(Real.log (majorant (growth (Nat.card (GI⧸Q)) t) T)+
                (∑' p : HinzGoldenSlope.PS,(N p)^(-2:ℝ))+1) := by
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
  refine ⟨?_,hh.trans (mul_le_mul_of_nonneg_left (by linarith) (slopeConstant_pos hη).le)⟩
  apply hB
  · simp only [Complex.add_im,ofReal_im,mul_im,I_re,I_im,ofReal_re,zero_mul,one_mul,zero_add]
    linarith
  · simp only [Complex.add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,zero_mul,one_mul,sub_zero,add_zero]
    linarith

theorem principal_angular_perron_band {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧ ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
      ∀ (k : ℤ), k≠0 →
        (1 : MulChar (GI⧸Q) ℂ) (Ideal.Quotient.mk Q (periodUnit:GI))*wave k 1=1 →
        ∀ T η : ℝ, 0≤T → 0<η → η≤1/8 →
          2*η≤δ/allModeError r s C (Nat.card (GI⧸Q)) k (T+2) →
          ∀ x y : ℝ, 1-η≤x → x≤2 → |y|≤T →
            removedAngular ht hn hr k Q ((x:ℂ)+I*(y:ℂ))≠0 ∧
            ‖logDeriv (removedAngular ht hn hr k Q) ((x:ℂ)+I*(y:ℂ))‖≤
              slopeConstant η*(Real.log (majorant (growth (Nat.card (GI⧸Q)) k) T)+
                (∑' p : HinzGoldenSlope.PS,(N p)^(-2:ℝ))+1) := by
  obtain ⟨C,δ,hC,hδ,hStrip⟩ := weighted_zero_free_strip ht hn hr
  refine ⟨C,δ,hC,hδ,?_⟩
  intro Q _ hQ k hk hp T η hT hη hη' hWidth x y hx hx' hy
  let m : ℝ := Nat.card (GI⧸Q)
  have hm : 1≤m := by
    change (1:ℝ)≤(Nat.card (GI⧸Q):ℝ)
    exact_mod_cast (show 1≤Nat.card (GI⧸Q) from Nat.card_pos)
  let w := twistedIdeal ht hn hr (1 : MulChar (GI⧸Q) ℂ) k
  let E := removedPrincipalData ht hn hr Q hQ k hk hp
  have hmW := twistedIdeal_mul ht hn hr (1 : MulChar (GI⧸Q) ℂ) hp
  have h1 := twistedIdeal_one ht hn hr (1 : MulChar (GI⧸Q) ℂ) hp
  have h0 : w ⊥=0 := by simp [w,twistedIdeal]
  have hw := twistedIdeal_norm_le ht hn hr (1 : MulChar (GI⧸Q) ℂ) (t:=(k:ℝ))
  have hkR : (k:ℝ)≠0 := by exact_mod_cast hk
  obtain ⟨E₂⟩ := squareData_exists ht hn hr Q hQ (1 : MulChar (GI⧸Q) ℂ) hp (Or.inr hkR)
  have hB (u : ℂ) (hu : |u.im|≤T+2) (huRe : 1-2*η≤u.re) : E.F u≠0 := by
    have hErr := allModeError_mono_height (r:=r) (s:=s) (C:=C) (t:=(k:ℝ))
      hm (by linarith : 0≤T+2) hu
    have hPos : 0<finiteModeError C m k u.im :=
      zero_lt_one.trans_le (finiteModeError_ge_one hC.le hm)
    have hSmall : finiteModeError C m k u.im≤allModeError r s C m k (T+2) :=
      (le_max_left _ _).trans hErr
    have hWidth' := hWidth.trans (div_le_div_of_nonneg_left hδ.le hPos hSmall)
    have hLeft : 1-δ/(1+3*C+4*error (growth m k) u.im+
        error (growth m (2*(k:ℝ))) (2*u.im))≤u.re := by
      unfold finiteModeError at hWidth'
      linarith
    have hh := hStrip w hmW h1 h0 hw E E₂ u.im u.re hLeft
    rw [show ((u.re:ℝ):ℂ)+I*((u.im:ℝ):ℂ)=u by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]] at hh
    exact hh
  have hh := weighted_logderiv_on_band ht hn hr w hmW h1 h0 hw E hη hη' hx hx' hy hB
  have hmaj := majorant_mono_height (growth_ge_one (t:=(k:ℝ)) hm) hT hy
  have hlog := Real.log_le_log (zero_lt_one.trans_le (majorant_ge_one
    (y:=y) (growth_ge_one (t:=(k:ℝ)) hm))) hmaj
  refine ⟨?_,hh.trans (mul_le_mul_of_nonneg_left (by linarith) (slopeConstant_pos hη).le)⟩
  apply hB
  · simp only [Complex.add_im,ofReal_im,mul_im,I_re,I_im,ofReal_re,zero_mul,one_mul,zero_add]
    linarith
  · simp only [Complex.add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,zero_mul,one_mul,sub_zero,add_zero]
    linarith

end GoldbachDot.HinzMitsuiPerronSlope

end

section
namespace GoldbachDot.HinzMitsuiPerronSlope
open Complex Real Filter Asymptotics
open HinzWeightedDiskData HinzFiniteHolomorphicGrowth HinzPrincipalComplexSlope
  HinzGoldenSlope HinzMitsuiRealQuadraticStrip HinzVaughan HinzMitsuiAngle HinzMitsuiShifted
  HinzMitsuiFiniteContinuation HinzAbelContinuation
open HinzMitsuiPrincipalDeletion
open scoped Topology

set_option maxHeartbeats 1200000 in
theorem actual_finite_perron_polylog_holomorphic {r s B : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hB : 0≤B) :
    ∃ k K : ℝ, 0<k ∧ 0<K ∧
      ∀ (L : ℝ), 1≤L → ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
        (Nat.card (GI⧸Q):ℝ)≤L^B →
        ∀ (ψ : MulChar (GI⧸Q) ℂ), ψ≠1 →
        ∀ t : ℝ, |t|≤L^B → ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 →
        ∀ x y : ℝ, 1-k/Real.sqrt L≤x → x≤1+1/L → |y|≤Real.exp (Real.sqrt L) →
          continued (twistedCoeff ht hn hr ψ t) ((x:ℂ)+I*(y:ℂ))≠0 ∧
          DifferentiableAt ℂ (logDeriv (continued (twistedCoeff ht hn hr ψ t))) ((x:ℂ)+I*(y:ℂ)) ∧
          ‖logDeriv (continued (twistedCoeff ht hn hr ψ t)) ((x:ℂ)+I*(y:ℂ))‖≤K*L := by
  obtain ⟨C,δ,hC,hδ,hSlope⟩ := actual_finite_perron_band ht hn hr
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
        have he := congrArg (fun z : ℝ=>z*(2*A)) hηS
        convert he using 1 <;> ring
      _ ≤ _ := (le_div_iff₀ (by positivity)).mp hkδ
  have hExc : 2*η<c*m^(-ε) := by
    have hh := polylog_siegel_margin hB hL hm hm' hε hε'
    calc
      _ = (2*k)*S⁻¹ := by unfold η; ring
      _ < c*S⁻¹ := mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hSp)
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hc.le
  have hslope := hS Q hQ ψ hψ t hCompat T η hT hη hηs hWidth (Or.inr (Or.inr hExc))
    x y hx hx2 hy
  have hLg : Real.log (majorant (growth m t) T)+(∑' p : HinzGoldenSlope.PS,(N p)^(-2:ℝ))+1≤P*S := by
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
  have hLp : 0≤Real.log (majorant (growth m t) T)+(∑' p : HinzGoldenSlope.PS,(N p)^(-2:ℝ))+1 := by
    have h := Real.log_nonneg (majorant_ge_one (y:=T) (growth_ge_one (t:=t) hm))
    have hh : 0≤(∑' p : HinzGoldenSlope.PS,(N p)^(-2:ℝ)) :=
      tsum_nonneg (fun p=>Real.rpow_nonneg (by linarith [N_ge_two p]) _)
    linarith
  have hz : (1:ℝ)/2<((x:ℂ)+I*(y:ℂ)).re := by
    simp only [Complex.add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,zero_mul,one_mul,sub_zero,add_zero]
    change 1-η≤x at hx
    linarith
  refine ⟨hslope.1,logDeriv_differentiableAt_of_halfplane
    (finite_angular_holomorphic ht hn hr Q ψ hψ t) hz hslope.1,?_⟩
  refine hslope.2.trans ((mul_le_mul hSc hLg hLp
    (by have h := inv_nonneg.mpr hk.le; positivity)).trans_eq ?_)
  unfold K
  have hp : S*S=L := Real.mul_self_sqrt (zero_le_one.trans hL)
  nlinarith only [congrArg (fun z : ℝ=>((2000+(14+k⁻¹)/J)*P)*z) hp]

set_option maxHeartbeats 1200000 in
theorem principal_angular_perron_polylog_holomorphic {r s B : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hB : 0≤B) :
    ∃ k K : ℝ, 0<k ∧ 0<K ∧
      ∀ (L : ℝ), 1≤L → ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
        (Nat.card (GI⧸Q):ℝ)≤L^B →
        ∀ j : ℤ, j≠0 → |(j:ℝ)|≤L^B →
          (1 : MulChar (GI⧸Q) ℂ) (Ideal.Quotient.mk Q (periodUnit:GI))*wave j 1=1 →
        ∀ x y : ℝ, 1-k/Real.sqrt L≤x → x≤1+1/L → |y|≤Real.exp (Real.sqrt L) →
          removedAngular ht hn hr j Q ((x:ℂ)+I*(y:ℂ))≠0 ∧
          DifferentiableAt ℂ (logDeriv (removedAngular ht hn hr j Q)) ((x:ℂ)+I*(y:ℂ)) ∧
          ‖logDeriv (removedAngular ht hn hr j Q) ((x:ℂ)+I*(y:ℂ))‖≤K*L := by
  obtain ⟨C,δ,hC,hδ,hSlope⟩ := principal_angular_perron_band ht hn hr
  let P := polylogEnvelopeConstant r s B
  have hP : 0<P := polylogEnvelopeConstant_pos r s hB
  let A := 1+3*C+9*HinzHorizontalZeroBound.diskConstant*P
  have hA : 0<A := by unfold A; positivity [HinzHorizontalZeroBound.diskConstant_pos]
  let k := min (1/8:ℝ) (δ/(2*A))
  have hk : 0<k := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hks : k≤1/8 := min_le_left _ _
  have hkδ : k≤δ/(2*A) := min_le_right _ _
  let J := Real.log (14/13:ℝ)
  have hJ : 0<J := Real.log_pos (by norm_num)
  let K := (2000+(14+k⁻¹)/J)*P
  have hK : 0<K := by unfold K; positivity
  refine ⟨k,K,hk,hK,?_⟩
  intro L hL Q _ hQ hm' j hj ht₁ hCompat x y hx hx' hy
  let t : ℝ := j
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
        have he := congrArg (fun z : ℝ=>z*(2*A)) hηS
        convert he using 1 <;> ring
      _ ≤ _ := (le_div_iff₀ (by positivity)).mp hkδ
  have hslope := hSlope Q hQ j hj hCompat T η hT hη hηs hWidth x y hx hx2 hy
  have hLg : Real.log (majorant (growth m t) T)+(∑' p : HinzGoldenSlope.PS,(N p)^(-2:ℝ))+1≤P*S := by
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
  have hLp : 0≤Real.log (majorant (growth m t) T)+(∑' p : HinzGoldenSlope.PS,(N p)^(-2:ℝ))+1 := by
    have h := Real.log_nonneg (majorant_ge_one (y:=T) (growth_ge_one (t:=t) hm))
    have hh : 0≤(∑' p : HinzGoldenSlope.PS,(N p)^(-2:ℝ)) :=
      tsum_nonneg (fun p=>Real.rpow_nonneg (by linarith [N_ge_two p]) _)
    linarith
  have hz : (1:ℝ)/2<((x:ℂ)+I*(y:ℂ)).re := by
    simp only [Complex.add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,zero_mul,one_mul,sub_zero,add_zero]
    change 1-η≤x at hx
    linarith
  refine ⟨hslope.1,logDeriv_differentiableAt_of_halfplane
    (removed_holomorphic ht hn hr j Q) hz hslope.1,?_⟩
  refine hslope.2.trans ((mul_le_mul hSc hLg hLp
    (by have h := inv_nonneg.mpr hk.le; positivity)).trans_eq ?_)
  unfold K
  have hp : S*S=L := Real.mul_self_sqrt (zero_le_one.trans hL)
  nlinarith only [congrArg (fun z : ℝ=>((2000+(14+k⁻¹)/J)*P)*z) hp]

end GoldbachDot.HinzMitsuiPerronSlope

end

section
namespace GoldbachDot.HinzPerronFiniteCount
open Complex Set HinzVaughan HinzMitsuiAngle HinzMitsuiShifted HinzAbelContinuation
  HinzMitsuiFiniteContinuation HinzPerronTwistedCoeff HinzPerronUnsmoothing
  HinzPerronUnsmoothRate HinzPerronCutoff HinzPerronRectangle HinzPrincipalComplexSlope
open scoped Topology

theorem actual_finite_count {r s B : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hB : 0≤B) :
    ∃ k C : ℝ, 0<k ∧ 0<C ∧
      ∀ x : ℝ, 1≤x → 1≤Real.log x →
        ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
        (Nat.card (GI⧸Q):ℝ)≤(Real.log x)^B →
        ∀ (ψ : MulChar (GI⧸Q) ℂ), ψ≠1 →
        ∀ t : ℝ, |t|≤(Real.log x)^B →
        ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 →
        ‖dirichletPrefix (weightMangoldt (twistedIdeal ht hn hr ψ t)) x‖≤
          C*(x*Real.log x*Real.exp (-k*Real.sqrt (Real.log x))) := by
  obtain ⟨k₀,K,hk₀,hK,hband⟩ :=
    HinzMitsuiPerronSlope.actual_finite_perron_polylog_holomorphic ht hn hr hB
  let k := min k₀ (1/8)
  let E := |principalError r s 0|
  let D := (4*K*kernelMass+16*K*Real.exp 1+2*Real.exp 1*(1+E))/(2*Real.pi)
  have hk : 0<k := lt_min hk₀ (by norm_num)
  have hk1 : k≤1/8 := min_le_right _ _
  have hk2 : k≤k₀ := min_le_left _ _
  have hD : 0≤D := by unfold D E; positivity [kernelMass_nonneg]
  refine ⟨k/4,9*D+8,by positivity,by positivity,?_⟩
  intro x hx hL Q _ hQ hmod ψ hψ t ht' hperiod
  let w := twistedIdeal ht hn hr ψ t
  let a := weightMangoldt w
  let G := fun z => -logDeriv (continued (twistedCoeff ht hn hr ψ t)) z
  have ha := weightMangoldt_dom (HinzMitsuiFiniteEuler.twistedIdeal_norm_le ht hn hr ψ (t:=t))
  change ‖dirichletPrefix a x‖≤_
  apply prefix_rate ha hx hL hk.le hk1 hD
  intro y hy
  have hy1 : 1≤y := hx.trans hy.1
  have hlog : Real.log x≤Real.log y := Real.log_le_log (by linarith) hy.1
  have hLy : 1≤Real.log y := hL.trans hlog
  have hpow : (Real.log x)^B≤(Real.log y)^B :=
    Real.rpow_le_rpow (by linarith) hlog hB
  have hf z (hz : z∈box (1-k/Real.sqrt (Real.log y)) (1+1/Real.log y)
      (Real.exp (Real.sqrt (Real.log y)))) : DifferentiableAt ℂ G z ∧ ‖G z‖≤K*Real.log y := by
    have hS : 0<Real.sqrt (Real.log y) := by positivity
    have hre : 1-k₀/Real.sqrt (Real.log y)≤z.re :=
      (sub_le_sub_left (div_le_div_of_nonneg_right hk2 hS.le) 1).trans hz.1.1
    have him := abs_le.mpr hz.2
    have he : (z.re:ℂ)+I*(z.im:ℂ)=z := by rw [mul_comm]; exact Complex.re_add_im z
    obtain ⟨_,hDiff,hNorm⟩ :=
      hband (Real.log y) hLy Q hQ (hmod.trans hpow) ψ hψ t (ht'.trans hpow)
        hperiod z.re z.im hre hz.1.2 him
    rw [he] at hDiff hNorm
    exact ⟨hDiff.neg,by simpa [G] using hNorm⟩
  exact cutoff_smoothed ht hn hr hy1 hLy hk.le hk1 hK.le (weightMangoldt_zero w) ha
    (fun z hz => (hf z hz).1.differentiableWithinAt) (fun z hz => (hf z hz).2)
    (fun _ hz => actual_finite_mangoldt_LSeries ht hn hr ψ hψ hperiod hz)

end GoldbachDot.HinzPerronFiniteCount

end

section
namespace GoldbachDot.HinzPerronPrimeOnly
open Complex Set HinzVaughan HinzMitsuiAngle HinzMitsuiShifted HinzPerronTwistedCoeff
  HinzPerronUnsmoothing HinzPerronFiniteCount HinzDivisorMoment HinzDivisorEnergy HinzSwitch HinzPrimePsiBridge

open scoped Classical

noncomputable def weightedTheta (w : Ideal GI→ℂ) (x : ℝ) : ℂ :=
  ∑ q ∈ bounded x with Prime q, (Real.log (normI q):ℂ)*w q

theorem prime_only_error {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {w : Ideal GI→ℂ} (hw : ∀ q,‖w q‖≤1) {x : ℝ} (hx : 1≤x) :
    ‖(∑ q ∈ bounded x,weightedIdeal w q)-weightedTheta w x‖≤
      (3*Real.sqrt x+1)*Real.log x := by
  classical
  have hprime : (∑ q ∈ bounded x with Prime q,weightedIdeal w q)=weightedTheta w x := by
    apply Finset.sum_congr rfl
    intro q hq
    have hp := (Finset.mem_filter.mp hq).2
    have h := lambdaI_power q hp 0
    unfold weightedIdeal
    simp only [Nat.zero_add,pow_one] at h
    rw [h]
  rw [←Finset.sum_filter_add_sum_filter_not (bounded x) (fun q => Prime q) (weightedIdeal w),
    hprime,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  have he : (∑ q ∈ bounded x with ¬Prime q,‖weightedIdeal w q‖) ≤
      ∑ q ∈ bounded x with ¬Prime q,lambdaI q := by
    apply Finset.sum_le_sum
    intro q _
    have hLambda : 0≤lambdaI q := by
      unfold lambdaI
      split_ifs with h
      · exact Real.log_nonneg (normI_ge_one h.choose_spec.1.ne_zero)
      · exact le_rfl
    rw [weightedIdeal,norm_mul,Complex.norm_of_nonneg hLambda]
    exact mul_le_of_le_one_right hLambda (hw _)
  exact he.trans (by
    rw [←primeIdealPsi_sub_theta]
    exact (primeIdealPsi_theta_error ht hn hr hx).2)


theorem actual_finite_theta_bound {r s B : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr : 1<r) (hB : 0≤B) :
    ∃ k C : ℝ, 0<k ∧ 0<C ∧
      ∀ x : ℝ, 1≤x → 1≤Real.log x →
        ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
        (Nat.card (GI⧸Q):ℝ)≤(Real.log x)^B →
        ∀ (ψ : MulChar (GI⧸Q) ℂ), ψ≠1 →
        ∀ t : ℝ, |t|≤(Real.log x)^B →
        ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 →
        ‖weightedTheta (twistedIdeal ht hn hr ψ t) x‖≤
          C*(x*Real.log x*Real.exp (-k*Real.sqrt (Real.log x))) := by
  obtain ⟨k₀,C,hk₀,hC,hcount⟩ := actual_finite_count ht hn hr hB
  let k := min k₀ (1/2)
  have hk : 0<k := lt_min hk₀ (by norm_num)
  have hkk : k≤k₀ := min_le_left _ _
  have hk2 : k≤1/2 := min_le_right _ _
  refine ⟨k,C+4,hk,by positivity,?_⟩
  intro x hx hL Q _ hQ hmod ψ hψ t ht' hperiod
  let w := twistedIdeal ht hn hr ψ t
  let L := Real.log x
  let S := Real.sqrt L
  let U := Real.exp (-k*S)
  have hx0 : 0<x := by linarith
  have hL0 : 0≤L := by dsimp [L]; linarith
  have hS1 : 1≤S := Real.one_le_sqrt.mpr hL
  have hS2 : S^2=L := Real.sq_sqrt hL0
  have hSL : S≤L := by nlinarith [mul_nonneg (show 0≤S-1 by linarith) (show 0≤S by linarith)]
  have hw := HinzMitsuiFiniteEuler.twistedIdeal_norm_le ht hn hr ψ (t:=t)
  have hp := hcount x hx hL Q hQ hmod ψ hψ t ht' hperiod
  rw [dirichletPrefix,weightMangoldt_prefix_eq w
    (twistedIdeal_mul ht hn hr ψ hperiod)
    (HinzMitsuiFiniteEuler.twistedIdeal_one ht hn hr ψ hperiod) hx0.le] at hp
  have hp' : ‖∑ q∈bounded x, weightedIdeal w q‖ ≤ C*(x*L*U) := hp.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hkk) (show 0≤S by linarith)])) (by positivity)) hC.le)
  have hR : Real.sqrt x≤x*U := by
    have h := Real.exp_le_exp.mpr (show (1/2:ℝ)*L≤L+(-k*S) by
      have h' := mul_le_mul_of_nonneg_right hk2 (show 0≤S by linarith)
      linarith)
    rw [Real.exp_add,show Real.exp L=x from Real.exp_log hx0] at h
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx0]
    change Real.exp (L*(1/2))≤x*U; rw [mul_comm L]; exact h
  have hP := prime_only_error ht hn hr hw hx
  have hE : (3*Real.sqrt x+1)*Real.log x≤4*(x*L*U) := by
    have h1 : 1≤Real.sqrt x := Real.one_le_sqrt.mpr hx
    calc
      _ ≤ (4*(x*U))*L := mul_le_mul_of_nonneg_right (by linarith) hL0
      _ = _ := by ring
  have he : weightedTheta w x = (∑ q∈bounded x, weightedIdeal w q) -
      ((∑ q∈bounded x, weightedIdeal w q)-weightedTheta w x) := by ring
  calc
    ‖weightedTheta w x‖ ≤ ‖∑ q∈bounded x,weightedIdeal w q‖ +
        ‖(∑ q∈bounded x,weightedIdeal w q)-weightedTheta w x‖ :=
      calc
        _ = ‖(∑ q∈bounded x, weightedIdeal w q) - ((∑ q∈bounded x, weightedIdeal w q)-weightedTheta w x)‖ := congrArg norm he
        _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := (add_le_add hp' (hP.trans hE)).trans_eq (by ring)

end GoldbachDot.HinzPerronPrimeOnly

end
