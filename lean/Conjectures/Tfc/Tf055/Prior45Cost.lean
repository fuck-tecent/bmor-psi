import Mathlib
import Conjectures.Tfc.Tf039.CriticalProfileFarCompactness
import Conjectures.Tfc.Tf039.AlphaZeroCriticalFatou

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.BoundScalar (Apache-2.0).
section UnitConjecturesTfcTf045BoundScalar
namespace TF45

theorem absorb {c k e : ℝ} (hc : 0<c) (hk : 0<k) (he : 0≤e) (A C : ℝ) :
    ∃ B : ℝ, 0<B ∧ ∀ M H F r : ℝ, 0≤M → 0≤H → k/2 ≤ r → r ≤ 2*k →
      c*M-C ≤ A-r/2*H+r*F → (∀ b : ℝ, 0 < b → b*F ≤ e*(M+b^2)) →
      M ≤ B ∧ H ≤ B := by
  let b := 1+4*k*e/c
  have hb : 0<b := by unfold b; positivity
  have hbe : 2*k*e ≤ c/2*b := by
    unfold b
    field_simp
    linarith
  let D := |A+C+2*k*e*b|+1
  have hd : 0<D := by unfold D; positivity
  refine ⟨max (D/(c/2)) (D/(k/4)), lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro M H F r hm hh hr hr' hf ht
  have hrf : r*F ≤ c/2*M+2*k*e*b := by
    apply le_of_mul_le_mul_right _ hb
    have h1 := mul_le_mul_of_nonneg_left (ht b hb) (show 0≤r by linarith)
    have h2 := mul_le_mul_of_nonneg_right hr' (show 0≤e*(M+b^2) by positivity)
    have h3 := mul_le_mul_of_nonneg_right hbe hm
    linarith only [h1,h2,h3]
  have hb' : c/2*M+k/4*H ≤ D := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_right hr hh,hrf,hf,le_abs_self (A+C+2*k*e*b)]
  exact ⟨le_trans ((le_div_iff₀ (by positivity : 0<c/2)).mpr
    (by linarith only [hb',mul_nonneg hk.le hh])) (le_max_left _ _),
    le_trans ((le_div_iff₀ (by positivity : 0<k/4)).mpr
    (by linarith only [hb',mul_nonneg hc.le hm])) (le_max_right _ _)⟩
end TF45
end UnitConjecturesTfcTf045BoundScalar

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.BoundCorr (Apache-2.0).
section UnitConjecturesTfcTf045BoundCorr
noncomputable section
namespace TF45
open MeasureTheory Filter Topology TfcTf000 TfcTf000.AlphaZero
variable {N : ℕ}

private lemma side {γ b r z a t : ℝ} (hg : 0 < γ) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (h : z ≤ 2*(1+r)) :
    2*b*z^(γ/2)*|a*t| ≤ (2:ℝ)^(γ/2)*((1+r)^γ*a^2 + b^2*t^2) := by
  by_cases hb : 0 ≤ b
  · have he := Real.rpow_le_rpow hz h (half_pos hg).le
    rw [Real.mul_rpow (by norm_num) (by positivity)] at he
    have hv := sq_nonneg ((1+r)^(γ/2)*|a|-b*|t|)
    rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs,← Real.rpow_mul_natCast (by positivity),
      Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at hv
    rw [abs_mul]
    have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*b*(|a| *|t|) by positivity)
    have hv' := mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (γ/2)) hv
    linarith only [he',hv']
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (abs_nonneg _)) (by positivity)

set_option maxHeartbeats 800000 in
lemma corrBound {γ b : ℝ} (hg : 0<γ) (h : Profile N) (hf : MemLp h 2 volume)
    (hm : massL2 h=1) (hi : Integrable (fun x=>(1+‖x‖)^γ*h x^2) volume)
    (hb : 0 < b) (z : Space N) :
    b*‖z‖^(γ/2)*|correlation h z| ≤ (2:ℝ)^(γ/2)*((∫ x,(1+‖x‖)^γ*h x^2) + b^2) := by
  let g (x : Space N) := (1+‖x‖)^γ*h x^2 + b^2*h x^2
  have hs : Integrable (fun x=>h x^2) volume := hf.integrable_sq
  have ig : Integrable g volume := hi.add (hs.const_mul (b^2))
  have iz : Integrable (fun x=>g (x-z)) volume := (integrable_translate_iff (u:=g) z).mpr ig
  have eg : (∫ x, g x) = (∫ x,(1+‖x‖)^γ*h x^2) + b^2 := by
    simp only [massL2,sq_abs,lebesgue] at hm
    unfold g
    rw [integral_add hi (hs.const_mul (b^2)),integral_const_mul,hm,mul_one]
  have em (x : Space N) : 2*b*‖z‖^(γ/2)*|h x*h (x-z)| ≤
      (2:ℝ)^(γ/2)*(g x + g (x-z)) := by
    have hn : ‖z‖ ≤ ‖x‖ + ‖x-z‖ := by simpa using norm_sub_le x (x-z)
    rcases le_total ‖x-z‖ ‖x‖ with hle|hle
    · apply (side (b:=b) (a:=h x) (t:=h (x-z)) hg (norm_nonneg x) (norm_nonneg z) (by linarith)).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold g
      linarith only [show 0 ≤ b^2*h x^2 by positivity,
        show 0 ≤ (1+‖x-z‖)^γ*h (x-z)^2 by positivity]
    · rw [mul_comm (h x)]
      apply (side (b:=b) (a:=h (x-z)) (t:=h x) hg (norm_nonneg (x-z)) (norm_nonneg z) (by linarith)).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold g
      linarith only [show 0 ≤ b^2*h (x-z)^2 by positivity,
        show 0 ≤ (1+‖x‖)^γ*h x^2 by positivity]
  have hc : Integrable (fun x => h x*h (x-z)) volume := correlation_integrable hf z
  have he := integral_mono (hc.abs.const_mul (2*b*‖z‖^(γ/2))) ((ig.add iz).const_mul ((2:ℝ)^(γ/2))) em
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_const_mul,integral_add ig iz,integral_sub_right_eq_self,eg] at he
  have he' := mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs
    (f:=fun x => h x*h (x-z)) (μ:=volume)) (show 0 ≤ 2*b*‖z‖^(γ/2) by positivity)
  unfold correlation lebesgue
  exact le_of_mul_le_mul_left (by rw [← mul_assoc,← mul_assoc]; refine (he'.trans he).trans_eq ?_; ring) (by norm_num : (0:ℝ) < 2)
end TF45
end
end UnitConjecturesTfcTf045BoundCorr

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.BoundFar (Apache-2.0).
section UnitConjecturesTfcTf045BoundFar
noncomputable section
namespace TF45
open MeasureTheory Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
variable {N : ℕ} {γ a b : ℝ}

def env (N : ℕ) (γ : ℝ) (z : Space N) : ℝ :=
  (2:ℝ)^((N:ℝ)+γ/4) * (2:ℝ)^(γ/2) * (1+‖z‖)^(-((N:ℝ)+γ/4))

lemma env_pos (z : Space N) : 0 ≤ env N γ z := by unfold env; positivity

lemma env_int (N : ℕ) (hg : 0<γ) : Integrable (env N γ) volume := by
  exact (integrable_one_add_norm (E:=Space N) (r:=(N:ℝ)+γ/4)
    (by simp; linarith)).const_mul _

lemma cost_nonneg (γ : ℝ) (h : Profile N) : 0 ≤ ∫ x,(1+‖x‖)^γ*h x^2 :=
  integral_nonneg fun _ => by positivity

lemma farPoint (hg : 0<γ) (h : Profile N) (hf : MemLp h 2 volume)
    (hm : massL2 h=1) (hi : Integrable (fun x=>(1+‖x‖)^γ*h x^2) volume)
    (hb : 0 < b) (ha : a≤γ/4) (z : Space N) :
    b*‖criticalFarKernel N a z * correlation h z‖ ≤
    env N γ z * ((∫ x,(1+‖x‖)^γ*h x^2)+b^2) := by
  have hm' := cost_nonneg γ h
  by_cases hz : z ∈ Metric.ball (0 : Space N) 1
  · simp only [criticalFarKernel,Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz),zero_mul,
      norm_zero,mul_zero]
    exact mul_nonneg (env_pos _) (by positivity)
  have h1 : 1≤‖z‖ := by simpa [Metric.mem_ball] using hz
  have h0 : 0<‖z‖ := one_pos.trans_le h1
  rw [criticalFarKernel,Set.indicator_of_mem (Set.mem_compl hz),Real.norm_eq_abs,abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos h0 _)]
  let r := (N:ℝ)+γ/4
  have hr : 0<r := by unfold r; positivity
  have hr' : ‖z‖^(a-(N:ℝ)) ≤ (2:ℝ)^r*(1+‖z‖)^(-r)*‖z‖^(γ/2) := by
    calc
      _ ≤ ‖z‖^(-r+γ/2) := Real.rpow_le_rpow_of_exponent_le h1 (by unfold r; linarith)
      _ = ‖z‖^(-r)*‖z‖^(γ/2) := Real.rpow_add h0 _ _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Real.rpow_neg h0.le,Real.rpow_neg (by positivity : 0 ≤ 1+‖z‖),← div_eq_mul_inv,
          ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        rw [← Real.mul_rpow (by norm_num) h0.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hr.le
  have hb' := corrBound hg h hf hm hi hb z
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr' (abs_nonneg _)) hb.le).trans ?_
  have hz' := mul_le_mul_of_nonneg_left hb' (show 0 ≤ (2:ℝ)^r*(1+‖z‖)^(-r) by positivity)
  unfold env
  unfold r at *
  linarith only [hz']

lemma far_meas {h : Profile N} (hf : MemLp h 2 volume) (a : ℝ) :
    AEStronglyMeasurable (fun z => criticalFarKernel N a z * correlation h z) volume :=
  ((criticalFarKernel_measurable N a).mul (continuous_correlation hf).measurable).aestronglyMeasurable

lemma farEst (hg : 0<γ) (h : Profile N) (hf : MemLp h 2 volume)
    (hm : massL2 h=1) (hi : Integrable (fun x=>(1+‖x‖)^γ*h x^2) volume)
    (hb : 0 < b) (ha : a≤γ/4) :
    b*farCorrelationIntegral a h ≤ (∫ z,env N γ z) * ((∫ x,(1+‖x‖)^γ*h x^2)+b^2) := by
  let F := fun z => criticalFarKernel N a z * correlation h z
  have he := (env_int N hg).mul_const ((∫ x,(1+‖x‖)^γ*h x^2)+b^2)
  have hh (z) := farPoint hg h hf hm hi hb ha z
  have hm' : Integrable (fun z=>b*F z) volume :=
    he.mono' ((far_meas hf a).const_mul b) (Eventually.of_forall fun z => by
      rw [norm_mul,Real.norm_of_nonneg hb.le]; exact hh z)
  unfold farCorrelationIntegral lebesgue
  rw [← integral_const_mul,← integral_mul_const]
  exact integral_mono hm' he fun z =>
    (mul_le_mul_of_nonneg_left (le_abs_self (F z)) hb.le).trans (by simpa only [Real.norm_eq_abs] using hh z)

theorem farLimit {B : ℝ} {a : ℕ→ℝ} {f : ℕ→Profile N} {h : Profile N}
    (_hn : 1≤N) (hg : 0<γ) (ha : Tendsto a atTop (𝓝 0))
    (hf : ∀ i, MemLp (f i) 2 volume ∧ massL2 (f i)=1) (hh : MemLp h 2 volume)
    (hm : massL2 h=1) (hs : Tendsto (fun i=>massL2 (f i-h)) atTop (𝓝 0))
    (hi : ∀ i, Integrable (fun x=>(1+‖x‖)^γ*f i x^2) volume)
    (hb : ∀ i,(∫ x,(1+‖x‖)^γ*f i x^2)≤B) :
    Tendsto (fun i=>farCorrelationIntegral (a i) (f i)) atTop (𝓝 (farCorrelationIntegral 0 h)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun z=>env N γ z*(B+1^2))
    (Eventually.of_forall fun i=>far_meas (hf i).1 _) ?_ ((env_int N hg).mul_const _) ?_
  · filter_upwards [ha.eventually (gt_mem_nhds (show 0<γ/4 by positivity))] with i he
    refine Eventually.of_forall fun z => ?_
    have hu := farPoint hg (f i) (hf i).1 (hf i).2 (hi i) one_pos he.le z
    rw [one_mul] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (add_le_add_left (hb i) _) (env_pos _))
  · exact Eventually.of_forall fun z => (criticalFarKernel_tendsto ha z).mul
      (unit_correlation_tendsto hf hh hm hs z)
end TF45
end
end UnitConjecturesTfcTf045BoundFar

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.Bound (Apache-2.0).
section UnitConjecturesTfcTf045Bound
/- Use the signed pair identity and its Gamma coefficient limits from Tf039. -/
namespace TF45
open MeasureTheory Filter Topology Set TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile

theorem slopeBound {N : ℕ} (hN : 1 ≤ N) {γ c : ℝ} (hg : 0<γ) (hc : 0<c) (C : ℝ) :
    ∃ B ε : ℝ, 0<B ∧ 0<ε ∧ ∀ a : ℝ, 0≤a → a<ε → ∀ h : Profile N, MemLp h 2 volume →
      massL2 h = 1 → Integrable (fun x => (1+‖x‖)^γ*h x^2) volume →
      (a=0 → FiniteNearForm h ∧ c*(∫ x,(1+‖x‖)^γ*h x^2)-C ≤ criticalForm h) →
      (0<a → Integrable (pairIntegrand (rieszKernel N a) h h) (volume.prod volume) ∧
        1+a*(c*(∫ x,(1+‖x‖)^γ*h x^2)-C) ≤ pairEnergy (rieszKernel N a) h h) →
      (∫ x,(1+‖x‖)^γ*h x^2) ≤ B ∧ extendedNearTranslationIntegral a h ≤ ENNReal.ofReal B := by
  let k := 1 / sphereCoefficient N
  have hk : 0<k := one_div_pos.mpr (sphereCoefficient_pos hN)
  let A := firstCoefficient N + 1
  have hA : firstCoefficient N < A := lt_add_one _
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have ev : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), a < (N:ℝ) ∧ a ≤ γ/4 ∧ (kernelMassFactor N a-1)/a ≤ A ∧
      k/2 ≤ rieszConstant N a/a ∧ rieszConstant N a/a ≤ 2*k := by
    have hl := rieszConstant_div_alpha_tendsto hN
    filter_upwards [(eventually_lt_nhds hn).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (show 0<γ/4 by positivity)).filter_mono nhdsWithin_le_nhds,
      (kernelMassFactor_first_order hN).eventually (gt_mem_nhds hA),
      hl.eventually (lt_mem_nhds (half_lt_self hk)),hl.eventually (gt_mem_nhds (show k<2*k by linarith))]
      with a h1 h2 h3 h4 h5
    exact ⟨h1,h2.le,h3.le,h4.le,h5.le⟩
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
  obtain ⟨B,hB,hb⟩ := absorb hc hk (integral_nonneg (env_pos (N:=N) (γ:=γ)) (μ:=volume)) A C
  refine ⟨B,ε,hB,hε,?_⟩
  intro a ha ha' h hf hm hi h0 h1
  let M := ∫ x,(1+‖x‖)^γ*h x^2
  have hm' : 0 ≤ M := cost_nonneg γ h
  have hn' := nearTranslationIntegral_nonneg a h
  rcases ha.eq_or_lt with e|hp
  · subst a
    obtain ⟨hfin,hcrit⟩ := h0 rfl
    have hu : c*M-C ≤ A-k/2*nearTranslationIntegral 0 h+k*farCorrelationIntegral 0 h := by
      unfold criticalForm at hcrit
      rw [hm,mul_one] at hcrit
      refine hcrit.trans ?_
      unfold k
      rw [show nearTranslationIntegral 0 h/(2*sphereCoefficient N) =
        1/sphereCoefficient N/2*nearTranslationIntegral 0 h by ring,
        show farCorrelationIntegral 0 h/sphereCoefficient N = 1/sphereCoefficient N*farCorrelationIntegral 0 h by ring]
      exact add_le_add_left (sub_le_sub_right hA.le _) _
    obtain ⟨hmb,hnb⟩ := hb M _ _ k hm' hn' (half_le_self hk.le) (by linarith) hu
      (fun _ ht => farEst hg h hf hm hi ht (by positivity))
    have hz : ENNReal.ofReal (nearTranslationIntegral 0 h) = extendedNearTranslationIntegral 0 h :=
      ofReal_integral_eq_lintegral_ofReal hfin
        (Eventually.of_forall fun z => criticalNearIntegrand_nonneg 0 h z)
    exact ⟨hmb,hz ▸ ENNReal.ofReal_le_ofReal hnb⟩
  · obtain ⟨han,hag,hf1,hr,hr'⟩ := he (show a ∈ Ioo 0 ε from ⟨hp,ha'⟩)
    obtain ⟨hint,hlo⟩ := h1 hp
    have hu : c*M-C ≤ (pairEnergy (rieszKernel N a) h h - massL2 h)/a := by
      rw [hm,le_div_iff₀ hp,mul_comm]
      exact le_sub_iff_add_le'.mpr hlo
    rw [(pairEnergy_first_order_identity hN hp han hf hint).2,hm,mul_one,
      show rieszConstant N a/(2*a) = rieszConstant N a/a/2 by ring] at hu
    obtain ⟨hmb,hnb⟩ := hb M _ _ _ hm' hn' hr hr'
      (hu.trans (add_le_add_left (sub_le_sub_right hf1 _) _))
      (fun _ ht => farEst hg h hf hm hi ht hag)
    rw [← nearTranslationIntegral_ofReal_eq hN hp han hf]
    exact ⟨hmb,ENNReal.ofReal_le_ofReal hnb⟩
end TF45
end UnitConjecturesTfcTf045Bound

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.Coercive (Apache-2.0).
section UnitConjecturesTfcTf045Coercive
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF45
variable {N : ℕ} {m : ℝ} {f g : Profile N}

variable {γ c a L : ℝ} {V : Profile N}

structure Test (a L : ℝ) (V f : Profile N) : Prop where
  ha : 0≤a
  hn : a<N
  hf : MemLp f 2 volume
  hu : massL2 f=1
  hi : Integrable (fun x => V x*f x^2) volume
  hz : a=0 → FiniteNearForm f ∧ (∫ x,V x*f x^2) ≤ L+criticalForm f
  ht : 0<a → Integrable (pairIntegrand (rieszKernel N a) f f) (volume.prod volume) ∧
    (∫ x,V x*f x^2) ≤ L+(pairEnergy (rieszKernel N a) f f-massL2 f)/a

lemma weightedMoment (hc : 0<c) (hw : ∀ᵐ x ∂volume, c*(1+‖x‖)^γ ≤ V x)
    (hf : MemLp f 2 volume) (hi : Integrable (fun x => V x*f x^2) volume) :
    Integrable (fun x => (1+‖x‖)^γ*f x^2) volume ∧
      c*(∫ x,(1+‖x‖)^γ*f x^2) ≤ ∫ x,V x*f x^2 := by
  have hm : AEStronglyMeasurable (fun x => (1+‖x‖)^γ*f x^2) volume :=
    ((measurable_const.add measurable_norm).pow_const γ).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.pow 2)
  have he : ∀ᵐ x ∂volume, c*((1+‖x‖)^γ*f x^2) ≤ V x*f x^2 := by
    filter_upwards [hw] with x hx
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hh := (hi.div_const c).mono' hm (by
    filter_upwards [he] with x hx
    rw [Real.norm_of_nonneg (by positivity),le_div_iff₀ hc,mul_comm]
    exact hx)
  refine ⟨hh,?_⟩
  rw [←integral_const_mul]
  exact integral_mono_ae (hh.const_mul _) hi he

variable {α l : ℕ → ℝ} {W h : ℕ → Profile N}
lemma testBounds (hn : 1≤N) (hg : 0<γ) (hc : 0<c)
    (ha : Tendsto α atTop (𝓝 0)) (hl : Tendsto l atTop (𝓝 L))
    (hw : ∀ i, ∀ᵐ x ∂volume,c*(1+‖x‖)^γ ≤ W i x) (ht : ∀ i, Test (α i) (l i) (W i) (h i)) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ i in atTop, (∫ x,(1+‖x‖)^γ*h i x^2) ≤ B ∧
      extendedNearTranslationIntegral (α i) (h i) ≤ ENNReal.ofReal B := by
  obtain ⟨B,ε,hB,hε,h⟩ := slopeBound hn hg hc (L+1)
  refine ⟨B,hB,?_⟩
  filter_upwards [ha.eventually (gt_mem_nhds hε),
    hl.eventually (gt_mem_nhds (lt_add_one L))] with i hi hi'
  have t := ht i
  obtain ⟨hm,hb⟩ := weightedMoment hc (hw i) t.hf t.hi
  apply h _ t.ha hi _ t.hf t.hu hm
  · intro hz
    obtain ⟨hz',hu⟩ := t.hz hz
    exact ⟨hz',by linarith⟩
  · intro hp
    obtain ⟨hp',hu⟩ := t.ht hp
    refine ⟨hp',?_⟩
    have hx := (le_div_iff₀ hp).mp (sub_le_iff_le_add'.mpr hu)
    rw [t.hu] at hx
    nlinarith [mul_le_mul_of_nonneg_left hb hp.le,mul_le_mul_of_nonneg_left hi'.le hp.le]
end TF45
end
end UnitConjecturesTfcTf045Coercive

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.Cost (Apache-2.0).
section UnitConjecturesTfcTf045Cost
-- Use the same near/far decomposition as TF45.slopeBound, now with a bounded moment.
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
namespace TF45
variable {N : ℕ} {γ c L : ℝ} {α l : ℕ → ℝ} {W h : ℕ → Profile N}

theorem testCost (hn : 1≤N) (hg : 0<γ) (hc : 0<c)
    (ha : Tendsto α atTop (𝓝 0)) (hl : Tendsto l atTop (𝓝 L))
    (hw : ∀ i, ∀ᵐ x ∂volume,c*(1+‖x‖)^γ ≤ W i x) (ht : ∀ i, Test (α i) (l i) (W i) (h i)) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ i in atTop, (∫ x,W i x*h i x^2) ≤ B := by
  obtain ⟨M,_,hM⟩ := testBounds hn hg hc ha hl hw ht
  let k := 1 / sphereCoefficient N
  have hk : 0 < k := one_div_pos.mpr (sphereCoefficient_pos hn)
  let A := firstCoefficient N + 1
  have hA : firstCoefficient N < A := lt_add_one _
  let D := ∫ z,env N γ z
  have hD : 0 ≤ D := integral_nonneg env_pos
  have ev : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), (kernelMassFactor N a - 1)/a < A ∧
      rieszConstant N a/a < 2*k :=
    ((kernelMassFactor_first_order hn).eventually (gt_mem_nhds hA)).and
      ((rieszConstant_div_alpha_tendsto hn).eventually (gt_mem_nhds (show k<2*k by linarith)))
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
  let B := L+1 + (A + D*(M+(2*k)^2))
  refine ⟨max 1 B,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  filter_upwards [ha.eventually (gt_mem_nhds hε), hl.eventually (gt_mem_nhds (lt_add_one L)),
    hM,ha.eventually (gt_mem_nhds (show 0<γ/4 by positivity))] with i hai hli hmi hgi
  have t := ht i
  have hi := (weightedMoment hc (hw i) t.hf t.hi).1
  have hb (a b : ℝ) (ha' : a≤γ/4) (hb : 0<b) (hb' : b≤2*k) :
      b*farCorrelationIntegral a (h i) ≤ D*(M+(2*k)^2) :=
    (farEst hg (h i) t.hf t.hu hi hb ha').trans
      (mul_le_mul_of_nonneg_left (add_le_add hmi.1 (pow_le_pow_left₀ hb.le hb' 2)) hD)
  apply le_trans _ (le_max_right 1 B)
  unfold B
  rcases t.ha.eq_or_lt with hz|hp
  · refine (t.hz hz.symm).2.trans (add_le_add hli.le ?_)
    have hfar := hb 0 k (by positivity) hk (by linarith)
    have hnz := div_nonneg (nearTranslationIntegral_nonneg 0 (h i))
      (mul_pos two_pos (sphereCoefficient_pos hn)).le
    unfold criticalForm
    rw [t.hu,mul_one,show farCorrelationIntegral 0 (h i)/sphereCoefficient N =
      k*farCorrelationIntegral 0 (h i) by unfold k; ring]
    linarith only [hA,hnz,hfar]
  · obtain ⟨h1,h2⟩ := he (show α i ∈ Ioo 0 ε from ⟨hp,hai⟩)
    obtain ⟨hint,hlo⟩ := t.ht hp
    refine hlo.trans (add_le_add hli.le ?_)
    rw [(pairEnergy_first_order_identity hn hp t.hn t.hf hint).2,t.hu,mul_one]
    have hfar := hb (α i) _ hgi.le (div_pos (rieszConstant_pos hp t.hn) hp) h2.le
    have hnz := mul_nonneg (div_pos (rieszConstant_pos hp t.hn) (mul_pos two_pos hp)).le
      (nearTranslationIntegral_nonneg (α i) (h i))
    linarith only [h1,hnz,hfar]
end TF45
end UnitConjecturesTfcTf045Cost
