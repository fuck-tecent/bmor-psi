import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part016
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part044
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part046
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part045

section
namespace GoldbachDot.HinzFiniteDeletionGrowth
open HinzMitsuiPrincipalDeletion HinzMitsuiFiniteRemoval HinzGoldenEuler
open HinzVaughan HinzGoldenSlope HinzMitsuiModes HinzMitsuiNormGrouping
open HinzMitsuiAngularContinuation HinzAbelContinuation UniqueFactorizationMonoid
open scoped Classical BigOperators NumberField
open Complex
noncomputable section
local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (1 : ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

theorem badHeight_norm_product_le {Q : Ideal GI} (hQ : Q≠⊥) :
    (∏ p ∈ badHeight Q, (N p)) ≤ Nat.card (GI ⧸ Q) := by
  let S := (badHeight Q).map fromHeight
  have hsub : S ⊆ (normalizedFactors Q).toFinset := by
    intro p hp
    obtain ⟨P,hP,rfl⟩ := Finset.mem_map.mp hp
    exact Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hQ).mpr
      ⟨Ideal.isPrime_of_prime (fromHeight_prime P),Ideal.dvd_iff_le.mp ((mem_badHeight hQ).mp hP)⟩)
  have hd : (∏ p ∈ S,p)∣Q := by
    exact (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans
      ((Multiset.toFinset_prod_dvd_prod _).trans (prod_normalizedFactors hQ).dvd)
  have hn := Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hQ))
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hd))
  have hne : (∏ p ∈ badHeight Q, (N p)) = (Ideal.absNorm (∏ p ∈ S,p):ℝ) := by
    rw [map_prod, Nat.cast_prod, Finset.prod_map]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    change (Ideal.absNorm p.asIdeal:ℝ) = (Ideal.absNorm (toGoldenIdeals p.asIdeal):ℝ)
    rw [transport_absNorm]
  rw [hne,← Ideal.absNorm_eq_natCard]
  exact_mod_cast hn

theorem removedAngular_bound {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) {Q : Ideal GI} (hQ : Q≠⊥) {z : ℂ} (hz : (1:ℝ)/2<z.re) :
    ‖removedAngular ht hn hr k Q z‖ ≤
      ‖z‖*(growthConstant r s k/(z.re-1/2)) * Nat.card (GI ⧸ Q) := by
  have hl (p : HinzGoldenSlope.PS) : ‖localFactor ht hn hr k p z‖ ≤ N p := by
    have hnR : 1 < N p := by linarith [N_ge_two p]
    have hn0 : 0<N p := zero_lt_one.trans hnR
    have ht0 : 0<z.re := by linarith
    have hh : ‖idealMode ht hn hr k (fromHeight p)*(Ideal.absNorm p.asIdeal:ℂ)^(-z)‖≤1 := by
      rw [norm_mul,idealMode_norm ht hn hr k _ (fromHeight_prime p).ne_zero,one_mul]
      change ‖(N p:ℂ)^(-z)‖≤1
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hn0,Complex.neg_re]
      exact (Real.rpow_lt_one_of_one_lt_of_neg hnR (neg_neg_of_pos ht0)).le
    have hb := norm_sub_le (1:ℂ) (idealMode ht hn hr k (fromHeight p)*(Ideal.absNorm p.asIdeal:ℂ)^(-z))
    rw [norm_one] at hb
    unfold localFactor
    exact hb.trans ((by linarith : (1:ℝ)+‖idealMode ht hn hr k (fromHeight p)*(Ideal.absNorm p.asIdeal:ℂ)^(-z)‖≤2).trans (N_ge_two p))
  rw [removedAngular,norm_mul,norm_prod]
  have hprod : (∏ p ∈ badHeight Q, ‖localFactor ht hn hr k p z‖) ≤ Nat.card (GI ⧸ Q) :=
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => hl p)).trans (badHeight_norm_product_le hQ)
  exact mul_le_mul (angular_centered_bound ht hn hr k hz) hprod (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    (norm_nonneg _ |>.trans (angular_centered_bound ht hn hr k hz))

end
end GoldbachDot.HinzFiniteDeletionGrowth

end

section
namespace GoldbachDot.HinzFiniteHolomorphicGrowth
open Complex HinzVaughan HinzAbelContinuation HinzMitsuiAngle HinzMitsuiShifted
open HinzMitsuiFiniteSquare HinzMitsuiFiniteContinuation HinzMitsuiPrincipalDeletion
open HinzMitsuiAngularContinuation HinzMitsuiNormGrouping HinzFiniteDeletionGrowth
open scoped Classical

noncomputable def growth (m t : ℝ) : ℝ := (m^2 + 34*m)*(1+2*Real.pi*|t|)

theorem growth_ge_one {m t : ℝ} (hm : 1≤m) : 1≤growth m t := by
  unfold growth
  have h : 0≤2*Real.pi*|t| := by positivity
  have hm' : 1≤m^2+34*m := by nlinarith
  exact (mul_le_mul hm' (show (1:ℝ)≤1+2*Real.pi*|t| by linarith) (by norm_num) (by linarith)).trans_eq' (by norm_num)

theorem finite_extension_bounded {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (hQ : Q≠⊥) (ψ : MulChar (GI ⧸ Q) ℂ)
    (hcompat : ψ (Ideal.Quotient.mk Q (periodUnit : GI))*wave t 1=1)
    (hposs : ψ≠1 ∨ t≠0) :
    ∃ H : ℂ→ℂ, DifferentiableOn ℂ H {z : ℂ | (1:ℝ)/2<z.re} ∧
      (∀ z : ℂ, 1<z.re → H z=LSeries (twistedCoeff ht hn hr ψ t) z) ∧
      (∀ z : ℂ, (1:ℝ)/2<z.re → ‖H z‖ ≤
        ‖z‖*(growth (Nat.card (GI ⧸ Q)) t/(z.re-1/2))) := by
  let m : ℝ := Nat.card (GI ⧸ Q)
  have hm : 1≤m := by
    change (1:ℝ)≤(Nat.card (GI ⧸ Q):ℝ)
    exact_mod_cast (Nat.card_pos (α:=GI ⧸ Q))
  by_cases hψ : ψ=1
  · subst ψ
    have ht0 : t≠0 := hposs.resolve_left (by simp)
    obtain ⟨k,hkt⟩ := principal_compatible_is_integer hcompat
    have hk : k≠0 := by
      intro h
      rw [h,Int.cast_zero] at hkt
      exact ht0 (by linarith)
    refine ⟨removedAngular ht hn hr k Q,removed_holomorphic ht hn hr k Q,?_,?_⟩
    · intro z hz
      exact removed_principal_agrees ht hn hr hk hkt Q hQ hcompat z hz
    · intro z hz
      have h := removedAngular_bound ht hn hr k hQ hz
      have hg : growthConstant r s k = 17*(1+2*Real.pi*|t|) := by simp [growthConstant,modeDensity,hk,hkt]
      rw [hg] at h
      apply h.trans
      have hnz : 0<z.re-1/2 := by linarith
      have hp : 0≤1+2*Real.pi*|t| := by positivity
      unfold growth
      have hm' : 17*m≤m^2+34*m := by nlinarith
      
      calc
        _ = ‖z‖ * ((17*m*(1+2*Real.pi*|t|))/(z.re-1/2)) := by
          change ‖z‖*(17*(1+2*Real.pi*|t|)/(z.re-1/2))*m = _
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm' hp) hnz.le) (norm_nonneg _)
  · refine ⟨continued (twistedCoeff ht hn hr ψ t),finite_angular_holomorphic ht hn hr Q ψ hψ t,?_,?_⟩
    · intro z hz
      exact finite_angular_agrees ht hn hr Q ψ hψ t hz
    · intro z hz
      apply (finite_angular_bound ht hn hr Q ψ hψ t hz).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply div_le_div_of_nonneg_right _ (by linarith)
      unfold growth
      exact mul_le_mul_of_nonneg_right (by change m^2+17*m≤m^2+34*m; nlinarith) (by positivity)

end GoldbachDot.HinzFiniteHolomorphicGrowth

end

section
namespace GoldbachDot.HinzFiniteZeroFreeStrip
open Complex HinzVaughan HinzAbelContinuation HinzMitsuiShifted HinzMitsuiAngle
open HinzMitsuiFiniteContinuation HinzMitsuiFiniteEuler HinzMitsuiFiniteSquare HinzMitsuiFiniteAngle
open HinzFiniteSlope HinzWeightedDiskData HinzWeightedStrip HinzFiniteHolomorphicGrowth
open scoped Classical NumberField

noncomputable def finiteData {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ)
    (hψ : ψ≠1) (hc : ψ (Ideal.Quotient.mk Q (periodUnit : GI))*wave t 1=1) :
    Data (twistedIdeal ht hn hr ψ t) (growth (Nat.card (GI ⧸ Q)) t) where
  F := continued (twistedCoeff ht hn hr ψ t)
  holomorphic := finite_angular_holomorphic ht hn hr Q ψ hψ t
  agrees z hz := by
    let w := twistedIdeal ht hn hr ψ t
    have h0 : w ⊥=0 := by simp [w,twistedIdeal]
    have hS := (weightedTransport w (twistedIdeal_mul ht hn hr ψ hc)
      (twistedIdeal_one ht hn hr ψ hc) h0 (twistedIdeal_norm_le ht hn hr ψ) z hz).2
    rw [finite_angular_agrees ht hn hr Q ψ hψ t hz,idealL,weightedCoeff_tsum w h0 z hS]
    rfl
  growth z hz := by
    apply (finite_angular_bound ht hn hr Q ψ hψ t hz).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply div_le_div_of_nonneg_right _ (by linarith)
    unfold finiteConstant growth
    have hm : (0:ℝ)≤Nat.card (GI ⧸ Q) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (by change
      ((Nat.card (GI ⧸ Q):ℝ)^2+17*(Nat.card (GI ⧸ Q):ℝ)) ≤
        ((Nat.card (GI ⧸ Q):ℝ)^2+34*(Nat.card (GI ⧸ Q):ℝ)); linarith) (by positivity)
  Dpos := growth_ge_one (by exact_mod_cast (Nat.card_pos (α:= GI ⧸ Q)))

theorem squareData_exists {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (hQ : Q≠⊥) (ψ : MulChar (GI ⧸ Q) ℂ)
    (hcompat : ψ (Ideal.Quotient.mk Q (periodUnit : GI))*wave t 1=1)
    (hsq : ψ^2≠1 ∨ t≠0) :
    Nonempty (Data (fun J => (twistedIdeal ht hn hr ψ t J)^2)
      (growth (Nat.card (GI ⧸ Q)) (2*t))) := by
  have hcomp := compatible_squared ψ hcompat
  have hposs : ψ^2≠1 ∨ 2*t≠0 := hsq.elim Or.inl (fun h => Or.inr (mul_ne_zero (by norm_num) h))
  obtain ⟨H,hH,hEq,hG⟩ := finite_extension_bounded ht hn hr Q hQ (ψ^2) hcomp hposs
  refine ⟨⟨H,hH,?_,hG,growth_ge_one (by exact_mod_cast (Nat.card_pos (α:=GI ⧸ Q)))⟩⟩
  intro z hz
  let w := twistedIdeal ht hn hr (ψ^2) (2*t)
  have h0 : w ⊥=0 := by simp [w,twistedIdeal]
  have hS := (weightedTransport w (twistedIdeal_mul ht hn hr (ψ^2) hcomp)
    (twistedIdeal_one ht hn hr (ψ^2) hcomp) h0 (twistedIdeal_norm_le ht hn hr (ψ^2)) z hz).2
  rw [hEq z hz,idealL]
  simp_rw [twistedIdeal_square ht hn hr ψ]
  rw [weightedCoeff_tsum w h0 z hS]
  rfl

 

theorem finite_mode_strip {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧
      ∀ (Q : Ideal GI) [Finite (GI ⧸ Q)], Q≠⊥ →
      ∀ (ψ : MulChar (GI ⧸ Q) ℂ), ψ≠1 →
      ∀ t : ℝ, ψ (Ideal.Quotient.mk Q (periodUnit : GI))*wave t 1=1 →
      (ψ^2≠1 ∨ t≠0) → ∀ y β : ℝ,
      1-δ/(1+3*C+4*error (growth (Nat.card (GI ⧸ Q)) t) y+
        error (growth (Nat.card (GI ⧸ Q)) (2*t)) (2*y))≤β →
      continued (twistedCoeff ht hn hr ψ t) ((β:ℂ)+I*(y:ℂ))≠0 := by
  obtain ⟨C,δ,hC,hδ,h⟩ := weighted_zero_free_strip ht hn hr
  refine ⟨C,δ,hC,hδ,?_⟩
  intro Q _ hQ ψ hψ t hcompat hsq y β hβ
  let w := twistedIdeal ht hn hr ψ t
  have h0 : w ⊥=0 := by simp [w,twistedIdeal]
  let E1 := finiteData ht hn hr Q ψ hψ hcompat
  obtain ⟨E2⟩ := squareData_exists ht hn hr Q hQ ψ hcompat hsq
  exact h w (twistedIdeal_mul ht hn hr ψ hcompat)
    (twistedIdeal_one ht hn hr ψ hcompat) h0 (twistedIdeal_norm_le ht hn hr ψ) E1 E2 y β hβ

end GoldbachDot.HinzFiniteZeroFreeStrip

end

section
namespace GoldbachDot.HinzMitsuiRealQuadraticStrip
open Complex Set Metric Filter
open HinzVaughan HinzMitsuiAngle HinzMitsuiShifted HinzMitsuiFiniteContinuation
  HinzMitsuiFiniteEuler HinzMitsuiRealLocalPositivity HinzAbelContinuation
  HinzFiniteZeroFreeStrip HinzFiniteHolomorphicGrowth HinzWeightedDiskData
  HinzPrincipalPole HinzGoldenEulerBoundary
open scoped Classical Topology

 


theorem quadratic_near_real_strip {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ C d : ℝ, 0<C ∧ 0<d ∧ d≤1/16 ∧
      ∀ (Q : Ideal GI) [Finite (GI⧸Q)] (ψ : MulChar (GI⧸Q) ℂ), ψ≠1 → ψ^2=1 →
        ψ (Ideal.Quotient.mk Q (periodUnit:GI))=1 →
        ∀ η : ℝ, 0<η → η≤d → η*(C+error (growth (Nat.card (GI⧸Q)) 0) 0)≤1/8 →
          ∀ β y : ℝ, 1-η/8≤β → β≤1 → y≠0 → |y|≤η/2 →
          continued (twistedCoeff ht hn hr ψ 0) ((β:ℂ)+I*(y:ℂ))≠0 := by
  obtain ⟨C,hC,hCbound⟩ := principal_logDeriv_remainder ht hn hr
  obtain ⟨U,hU,hUi⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hCbound
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.mp hU
  let d := min (δ/2) (1/16)
  have hd : 0<d := lt_min (by linarith) (by norm_num)
  have hds : d≤1/16 := min_le_right _ _
  have hdδ : d<δ := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨C,d,hC,hd,hds,?_⟩
  intro Q _ ψ hψ0 hψ₂ hψ η hη hηd herror β y hβ hβ' hy hy' hzero
  let x := 1+η
  have hx : 1<x := by dsimp [x]; linarith
  have hx2 : x≤2 := by dsimp [x]; linarith
  have hxU : x∈U := by
    apply hδU
    rw [mem_ball,Real.dist_eq,show x-1=η by dsimp [x]; ring,abs_of_pos hη]
    exact hηd.trans_lt hdδ
  have hP : |(logDeriv (angularL ht hn hr 0) (x:ℂ)).re + (x-1)⁻¹| ≤ C := hUi ⟨hxU,hx⟩
  have hP' : -(logDeriv (angularL ht hn hr 0) (x:ℂ)).re ≤ η⁻¹+C := by
    rw [show x-1=η by dsimp [x]; ring,abs_le] at hP
    linarith only [hP.1]
  let w := twistedIdeal ht hn hr ψ 0
  have hc : ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave 0 1=1 := by simp [hψ,wave]
  let E := finiteData ht hn hr Q ψ hψ0 hc
  have hm := twistedIdeal_mul ht hn hr ψ hc
  have h1 := twistedIdeal_one ht hn hr ψ hc
  have h0 : w ⊥=0 := by simp [w,twistedIdeal]
  have hw := twistedIdeal_norm_le ht hn hr ψ (t:=0)
  have hs := quadratic_ideal_value ht hn hr ψ hψ₂
  have hβ'' : (9/10:ℝ)≤β := by linarith
  have hy'' : |y|≤1/16 := by linarith
  have hzero' := quadratic_zero_conj ht hn hr ψ hψ₂ hzero
  have hL := weighted_real_pair_bound ht hn hr w hm h1 h0 hw E hx hx2 hβ'' hβ' hy hy'' hzero hzero'
  have hS := real_weight_pair_sign ht hn hr w hm h1 h0 hw hs hx
  have hA := paired_strip_arithmetic hη (rfl : x=1+η) hβ hβ' hy'
  have hbad : (5/4:ℝ)/η≤η⁻¹+(C+error (growth (Nat.card (GI⧸Q)) 0) 0) := by
    linarith only [hP',hL,hS,hA]
  have hmax : C+error (growth (Nat.card (GI⧸Q)) 0) 0 ≤ (1/8:ℝ)/η :=
    (le_div_iff₀ hη).mpr (by rwa [mul_comm])
  have hbb : (5/4:ℝ)/η ≤ (9/8:ℝ)/η := by
    have hh : (5/4:ℝ)/η≤η⁻¹+(1/8:ℝ)/η := by linarith only [hbad,hmax]
    convert hh using 1 <;> ring
  exact (not_le_of_gt (show (9/8:ℝ)<5/4 by norm_num)) ((div_le_div_iff_of_pos_right hη).mp hbb)

end GoldbachDot.HinzMitsuiRealQuadraticStrip

end

section
namespace GoldbachDot.HinzMitsuiRealQuadraticStrip
open Complex Set
open HinzVaughan HinzMitsuiAngle HinzMitsuiShifted HinzMitsuiFiniteContinuation
  HinzMitsuiFiniteEuler HinzMitsuiRealLocalPositivity HinzAbelContinuation
  HinzFiniteZeroFreeStrip HinzFiniteHolomorphicGrowth HinzWeightedDiskData
  HinzPrincipalPole HinzGoldenEulerBoundary HinzWeightedHorizontal
open scoped Classical

 

theorem shifted_pole_bound {η y : ℝ} (hη : 0<η) (hy : η/2≤|y|) :
    ((((η:ℂ)+2*I*(y:ℂ))⁻¹).re) ≤ (1/2:ℝ)/η := by
  have hy' : η≤2*|y| := by linarith
  have hy2 : η^2≤(2*|y|)^2 := pow_le_pow_left₀ hη.le hy' _
  rw [mul_pow,sq_abs] at hy2
  have he : ((((η:ℂ)+2*I*(y:ℂ))⁻¹).re)=η/(η^2+4*y^2) := by
    rw [Complex.inv_re,Complex.normSq_apply]
    simp only [add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,zero_mul,one_mul,
      zero_add,sub_zero,add_zero,re_ofNat,im_ofNat]
    ring_nf
  rw [he]
  apply (div_le_div_iff₀ (by positivity) hη).mpr
  nlinarith

 


theorem quadratic_far_strip_of_principal {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} [Finite (GI⧸Q)] (ψ : MulChar (GI⧸Q) ℂ) (hψ0 : ψ≠1) (hψ₂ : ψ^2=1)
    (hψ : ψ (Ideal.Quotient.mk Q (periodUnit:GI))=1)
    {η β y E₀ E₂ : ℝ} (hη : 0<η) (hηsmall : η≤1/16)
    (hβ : 1-η/8≤β) (hβ' : β≤1) (hy : η/2≤|y|)
    (hP0 : -(logDeriv (angularL ht hn hr 0) ((1+η:ℝ):ℂ)).re ≤ η⁻¹+E₀)
    (hP2 : -(logDeriv (angularL ht hn hr 0) (((1+η:ℝ):ℂ)+2*I*(y:ℂ))).re ≤
      ((((η:ℂ)+2*I*(y:ℂ))⁻¹).re)+E₂)
    (hsmall : η*(3*E₀+4*error (growth (Nat.card (GI⧸Q)) 0) y+E₂)≤1/32) :
    continued (twistedCoeff ht hn hr ψ 0) ((β:ℂ)+I*(y:ℂ))≠0 := by
  intro hzero
  let x := 1+η
  have hx : 1<x := by dsimp [x]; linarith
  have hx2 : x≤2 := by dsimp [x]; linarith
  let w := twistedIdeal ht hn hr ψ 0
  have hc : ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave 0 1=1 := by simp [hψ,wave]
  let E := finiteData ht hn hr Q ψ hψ0 hc
  have hm := twistedIdeal_mul ht hn hr ψ hc
  have h1 := twistedIdeal_one ht hn hr ψ hc
  have h0 : w ⊥=0 := by simp [w,twistedIdeal]
  have hw := twistedIdeal_norm_le ht hn hr ψ (t:=0)
  have hs := quadratic_ideal_value ht hn hr ψ hψ₂
  have hL := (weighted_horizontal_bounds ht hn hr w hm h1 h0 hw E y hx hx2).2 β
    (by linarith) hβ' hzero
  have hS := real_mixed_341 ht hn hr w hm h1 h0 hw hs hx y
  have hP0' : -(logDeriv (angularL ht hn hr 0) (x:ℂ)).re ≤ η⁻¹+E₀ := hP0
  have hP2' : -(logDeriv (angularL ht hn hr 0) ((x:ℂ)+2*I*(y:ℂ))).re ≤
      (1/2:ℝ)/η+E₂ := hP2.trans (by linarith only [shifted_pole_bound hη hy])
  have hup : 4*(x-β)⁻¹ ≤ 3*η⁻¹+(1/2:ℝ)/η+(3*E₀+4*error (growth (Nat.card (GI⧸Q)) 0) y+E₂) := by
    linarith only [hP0',hP2',hL,hS]
  have hE : 3*E₀+4*error (growth (Nat.card (GI⧸Q)) 0) y+E₂≤(1/32:ℝ)/η :=
    (le_div_iff₀ hη).mpr (by rwa [mul_comm])
  have hD : 0<x-β := by linarith
  have hD' : x-β≤(9/8:ℝ)*η := by dsimp [x]; linarith
  have hlo : (32/9:ℝ)/η≤4*(x-β)⁻¹ := by
    calc
      _ = 4*((9/8:ℝ)*η)⁻¹ := by rw [mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) hD).mpr hD') (by norm_num)
  have hbad : (32/9:ℝ)/η ≤ (113/32:ℝ)/η := by
    have hh : (32/9:ℝ)/η≤3*η⁻¹+(1/2:ℝ)/η+(1/32:ℝ)/η := by linarith only [hup,hE,hlo]
    convert hh using 1 <;> ring
  exact (not_le_of_gt (show (113/32:ℝ)<32/9 by norm_num)) ((div_le_div_iff_of_pos_right hη).mp hbad)

end GoldbachDot.HinzMitsuiRealQuadraticStrip

end
