import Mathlib
import Conjectures.Tfc.Tf042.Variation

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.Taylor (Apache-2.0).
section UnitConjecturesTfcTf045Taylor
namespace TF45
open Filter Topology

private theorem scalarLimit (m : ℝ) :
    Tendsto (fun x : ℝ => (|1+x|^m + |1-x|^m - 2) / x^2)
      (𝓝[≠] 0) (𝓝 (m*(m-1))) := by
  let f := fun x : ℝ => (1+x)^m + (1-x)^m - 2
  let g := fun x : ℝ => m * (1+x)^(m-1) - m * (1-x)^(m-1)
  have plus (x : ℝ) : HasDerivAt (fun y : ℝ => 1+y) 1 x :=
    (hasDerivAt_id' x).const_add 1
  have minus (x : ℝ) : HasDerivAt (fun y : ℝ => 1-y) (-1) x :=
    (hasDerivAt_id' x).const_sub 1
  have df (x : ℝ) (hp : 0 < 1+x) (hm : 0 < 1-x) : HasDerivAt f (g x) x := by
    convert (((plus x).rpow_const (p := m) (Or.inl hp.ne')).add
      ((minus x).rpow_const (p := m) (Or.inl hm.ne'))).sub_const 2 using 1
    dsimp [g]
    ring
  have dg : HasDerivAt g (2 * (m*(m-1))) 0 := by
    convert (((plus 0).rpow_const (p := m-1) (Or.inl (by norm_num))).const_mul m).sub
      (((minus 0).rpow_const (p := m-1) (Or.inl (by norm_num))).const_mul m) using 1
    simp only [add_zero, sub_zero, Real.one_rpow]
    ring
  have near : ∀ᶠ x : ℝ in 𝓝[≠] 0, 0 < 1+x ∧ 0 < 1-x := by
    have h : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [h] with x hx
    obtain ⟨h1,h2⟩ := hx
    constructor <;> linarith
  have lim : Tendsto (fun x : ℝ => f x / x^2) (𝓝[≠] 0) (𝓝 (m*(m-1))) := by
    apply HasDerivAt.lhopital_zero_nhdsNE (f' := g) (g' := fun x => 2*x)
    · exact near.mono fun x h => df x h.1 h.2
    · exact Eventually.of_forall fun x => by simpa using hasDerivAt_pow 2 x
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_ne_zero two_ne_zero (show x ≠ 0 from hx)
    · have h0 : f 0 = 0 := by norm_num [f]
      simpa only [h0] using ((df 0 (by norm_num) (by norm_num)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)))
    · have h : ContinuousAt (fun x : ℝ => x^2) 0 := by fun_prop
      simpa only [zero_pow (by decide : 2 ≠ 0)] using (h.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)))
    · have h0 : g 0 = 0 := by simp [g]
      have h := dg.tendsto_slope_zero.div_const (2 : ℝ)
      simp only [zero_add, h0, sub_zero, smul_eq_mul] at h
      rw [show 2 * (m * (m - 1)) / 2 = m * (m - 1) by ring] at h
      exact h.congr' (Eventually.of_forall fun x => by simp only [div_eq_mul_inv, mul_inv_rev]; ring)
  exact lim.congr' (near.mono fun x h => by simp [f, abs_of_pos h.1, abs_of_pos h.2])

theorem scalarTaylor {m : ℝ} (hm : 1 < m) (hu : m < 2) :
    ∃ (R : ℝ → ℝ) (C : ℝ), ContinuousAt R 0 ∧ R 0 = m*(m-1) ∧
      (∀ x, |R x| ≤ C) ∧ ∀ x, |1+x|^m + |1-x|^m - 2 = R x*x^2 := by
  let F := fun x : ℝ => |1+x|^m + |1-x|^m - 2
  let R := fun x : ℝ => if x = 0 then m*(m-1) else F x / x^2
  have R0 : R 0 = m*(m-1) := ite_eq_left rfl
  have hc : Continuous R := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x = 0
    · subst x
      rw [continuousAt_iff_punctured_nhds, R0]
      exact (scalarLimit m).congr' (eventually_mem_nhdsWithin.mono fun y hy =>
        (ite_eq_right (show y ≠ 0 from hy)).symm)
    · have hm0 : 0 ≤ m := by linarith
      have hF : Continuous F := by unfold F; fun_prop
      exact (hF.continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero 2 hx)).congr
        ((eventually_ne_nhds hx).mono fun y hy => (ite_eq_right hy).symm)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨R, max C 10, hc.continuousAt, R0, ?_, ?_⟩
  · intro x
    by_cases hx : |x| ≤ 1
    · exact le_max_of_le_left (by simpa using hC x (abs_le.mp hx))
    have hx1 : 1 ≤ |x| := le_of_not_ge hx
    have hx0 : x ≠ 0 := abs_pos.mp (by linarith)
    have hsq : 1 ≤ x^2 := by nlinarith [sq_abs x]
    have aux (a : ℝ) (ha : |a| ≤ 1+|x|) : |a|^m ≤ 4*x^2 := by
      calc
        _ ≤ (1+|x|)^m := Real.rpow_le_rpow (abs_nonneg _) ha (by linarith)
        _ ≤ (1+|x|)^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hu.le
        _ ≤ 4*x^2 := by rw [Real.rpow_two]; nlinarith [sq_abs x]
    have hp := aux (1+x) (by simpa using abs_add_le (1 : ℝ) x)
    have hn := aux (1-x) (by simpa using abs_sub (1 : ℝ) x)
    apply le_max_of_le_right
    simp only [R, ite_eq_right hx0, abs_div, abs_of_nonneg (sq_nonneg x)]
    rw [div_le_iff₀ (sq_pos_of_ne_zero hx0), abs_le]
    unfold F
    constructor <;> linarith [Real.rpow_nonneg (abs_nonneg (1+x)) m,
      Real.rpow_nonneg (abs_nonneg (1-x)) m]
  · intro x
    by_cases hx : x = 0
    · subst x
      norm_num
    · exact (div_mul_cancel₀ (F x) (pow_ne_zero 2 hx)).symm.trans
        (by simp [R, hx])

end TF45
end UnitConjecturesTfcTf045Taylor

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.HessianPure (Apache-2.0).
section UnitConjecturesTfcTf045HessianPure
open Real Filter Set Topology

namespace TF45

theorem secondLog {m H D J M R E Y : ℝ} {B : ℝ → ℝ}
    (hm : 0 < m) (hh : 0 ≤ H)
    (h0 : B 0 = 1) (h1 : HasDerivAt B D 0)
    (h2 : Tendsto (fun t => (B t+B (-t)-2*B 0)/t^2) (𝓝[≠] 0) (𝓝 J))
    (hg : ∀ t, 0 < B t ∧ R*(M+2*t*Y+t^2*E - (1+t^2*H)*M) ≤
      (1+t^2*H)*(2*log (B t)-m*log (1+t^2*H))) :
    R*(E-H*M) ≤ J-D^2-m*H := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ha : Tendsto (fun t => 1+t^2*H) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (((ht.pow 2).mul_const H).const_add 1)
  have hs : Tendsto (fun t => (B t-1)/t) (𝓝[≠] 0) (𝓝 D) := by
    simpa only [zero_add,h0,smul_eq_mul,div_eq_inv_mul] using h1.tendsto_slope_zero
  have hs' : Tendsto (fun t => (B (-t)-1)/t) (𝓝[≠] 0) (𝓝 (-D)) := by
    have hn : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id' (0:ℝ)).neg
    have hn' : HasDerivAt B D (-0) := by simpa using h1
    simpa only [Function.comp_apply,zero_add,neg_zero,h0,mul_neg_one,smul_eq_mul,
      div_eq_inv_mul] using (hn'.comp 0 hn).tendsto_slope_zero
  rw [h0] at h2
  have lim := (ha.mul (h2.add (hs.mul hs'))).sub_const (m*H)
  rw [one_mul,mul_neg,← sq,← sub_eq_add_neg] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ht0 : t ≠ 0 := ht'
  obtain ⟨hb,hb'⟩ := hg t
  obtain ⟨hc,hc'⟩ := hg (-t)
  rw [neg_sq] at hc'
  have hA : 0 < 1+t^2*H := by positivity
  have hlog := log_le_sub_one_of_pos (mul_pos hb hc)
  rw [log_mul hb.ne' hc.ne'] at hlog
  have hl := mul_le_mul_of_nonneg_left hlog hA.le
  have hl' := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hA)) hA.le
  rw [log_inv,mul_sub,mul_inv_cancel₀ hA.ne'] at hl'
  have ht2 : 0 < t^2 := sq_pos_of_ne_zero ht0
  change _ ≤ (1+t^2*H)*((B t+B (-t)-2*1)/t^2+(B t-1)/t*((B (-t)-1)/t))-m*H
  rw [div_mul_div_comm,← sq,← add_div,← mul_div_assoc,le_sub_iff_add_le,
    le_div_iff₀ ht2]
  linarith only [hb',hc',hl,mul_le_mul_of_nonneg_left hl' hm.le]

end TF45
end UnitConjecturesTfcTf045HessianPure

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.HessianIntegral (Apache-2.0).
section UnitConjecturesTfcTf045HessianIntegral
open MeasureTheory Real Filter Set Topology

namespace TF45

theorem secondIntegral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {m : ℝ} {f h : X → ℝ} (hm : 1 < m) (hu : m < 2)
    (hp : ∀ᵐ x ∂μ, 0 < f x)
    (hi : Integrable (fun x => f x^(m-2)*h x^2) μ)
    (hb : ∀ t : ℝ, Integrable (fun x => |f x+t*h x|^m) μ) :
    let B := fun t : ℝ => ∫ x, |f x+t*h x|^m ∂μ
    Tendsto (fun t => (B t+B (-t)-2*B 0)/t^2) (𝓝[≠] 0)
      (𝓝 (m*(m-1)*(∫ x, f x^(m-2)*h x^2 ∂μ))) := by
  obtain ⟨R,C,hR,h0,hC,hr⟩ := scalarTaylor hm hu
  let F := fun t x => |f x+t*h x|^m
  let D := fun (t : ℝ) x => (F t x + F (-t) x - 2*F 0 x)/t^2
  let W := fun x => f x^(m-2)*h x^2
  have eq (x) (hx : 0 < f x) (t : ℝ) (ht : t ≠ 0) :
      D t x = R (t*h x/f x)*W x := by
    have h1 : f x + t*h x = f x * (1+t*h x/f x) := by field_simp
    have h2 : f x + -t*h x = f x * (1-t*h x/f x) := by field_simp; ring
    unfold D F W
    rw [h1,h2,abs_mul,abs_mul,zero_mul,add_zero,abs_of_pos hx,
      Real.mul_rpow hx.le (abs_nonneg _),Real.mul_rpow hx.le (abs_nonneg _),
      Real.rpow_sub hx,Real.rpow_two]
    have e := hr (t*h x/f x)
    rw [show f x^m*|1+t*h x/f x|^m+f x^m*|1-t*h x/f x|^m-2*f x^m =
      f x^m*(|1+t*h x/f x|^m+|1-t*h x/f x|^m-2) by ring,e]
    field_simp
  have hm' (t) : Integrable (D t) μ :=
    (((hb t).add (hb (-t)) : Integrable (fun x => |f x+t*h x|^m + |f x+ -t*h x|^m) μ).sub ((hb 0).const_mul 2)).div_const _
  have lim : Tendsto (fun t => ∫ x, D t x ∂μ) (𝓝[≠] 0)
      (𝓝 (∫ x, m*(m-1)*W x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C*‖W x‖)
      (.of_forall fun t => (hm' t).aestronglyMeasurable) ?_ (hi.norm.const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [hp] with x hx
      rw [eq x hx t ht,norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    filter_upwards [hp] with x hx
    have ht : Tendsto (fun t : ℝ => t*h x/f x) (𝓝[≠] 0) (𝓝 0) := by
      have ht0 : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (ht0.mul_const (h x)).div_const (f x)
    rw [← h0]
    apply ((hR.tendsto.comp ht).mul_const (W x)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (eq x hx t ht').symm
  rw [integral_const_mul] at lim
  apply lim.congr'
  refine .of_forall fun t => ?_
  dsimp only [D,F]
  rw [integral_div,← integral_add (hb t) (hb (-t)),← integral_const_mul,
    ← integral_sub (show Integrable (fun x => |f x+t*h x|^m + |f x+ -t*h x|^m) μ from
      (hb t).add (hb (-t))) ((hb 0).const_mul 2)]

end TF45
end UnitConjecturesTfcTf045HessianIntegral

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.Hessian (Apache-2.0).
section UnitConjecturesTfcTf045Hessian
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry Dot042

namespace TF45
variable {N : ℕ} {m : ℝ} {f g h : Profile N}

-- Retain the logarithmic term in the normalization estimate of Tf042.Obstruction.
theorem logGauge (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : IsGlobalMaximizer N m f) (hg : Domain m g) (hA : 0 < massL2 g) :
    0 < localLq m g ∧ (N:ℝ)*(2-m)*(criticalForm g - massL2 g * criticalForm f) ≤
      massL2 g * (2*log (localLq m g) - m*log (massL2 g)) := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hp : 1 < 2/m := (one_lt_div hm).mpr hu
  have hd : 0 < 2-m := by linarith
  have he : 2/(2/m) = m := by field_simp
  have hab := hg.abs
  rw [←he] at hab
  have ha : 0 < massL2 |g| := by rwa [mass_abs]
  have hr := hab.raw (zero_lt_one.trans hp) (Eventually.of_forall fun _ => abs_nonneg _) ha
  have hb := hr.mass_pos
  have hf' := hf
  rw [←he] at hf'
  have hh := hr.compare hn hp hf'
  have hq : localLq m |g| = localLq m g := by simp [localLq,absPow]
  rw [he,hq] at hb
  rw [he,hq,mass_abs] at hh
  refine ⟨hb, ?_⟩
  have h1 : (N:ℝ)*(2-m)*(criticalForm |g| - massL2 g * criticalForm f) ≤
      massL2 g * (2*log (localLq m g) - m*log (massL2 g)) := by
    rw [show 2/m-1 = (2-m)/m by field_simp] at hh
    field_simp at hh
    linarith
  have h2 := mul_le_mul_of_nonneg_left (energy_abs hn hm hu hg)
    (show 0 ≤ (N:ℝ)*(2-m) by positivity)
  linarith only [h1,h2]

theorem hessian (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hh : Domain m h)
    (hd : dot f h = 0) (hp : ∀ᵐ x ∂volume, 0 < f x)
    (hi : Integrable (fun x => f x^(m-2)*h x^2) volume) :
    let L := m/((N:ℝ)*(2-m))
    m*L*(testPair m f h)^2 ≤ (criticalForm f-L)*massL2 h +
      L*(m-1)*(∫ x, f x^(m-2)*h x^2) - criticalForm h := by
  have hm0 := zero_lt_one.trans hm
  obtain ⟨hg,hf'⟩ := domain_max hn hm0 hu hf
  let B := fun t => localLq m (perturb f h t)
  have h0 : perturb f h 0 = f := by ext x; simp [perturb,P2Mass.amplitude]
  have hb : B 0 = 1 := by unfold B; rw [h0,hg.1.moment_m]
  have hd' : HasDerivAt B (m*testPair m f h) 0 :=
    power_variation hm hf' hh hg.1.nonnegative
  have h2 : Tendsto (fun t => (B t+B (-t)-2*B 0)/t^2) (𝓝[≠] 0)
      (𝓝 (m*(m-1)*(∫ x, f x^(m-2)*h x^2))) :=
    secondIntegral hm hu hp hi fun t =>
      finite_power_integrable hm0 (hf'.lm.add (hh.lm.const_mul t))
  have he := secondLog (M:=criticalForm f) (R:=(N:ℝ)*(2-m)) (E:=criticalForm h)
    (Y:=mixed f h) hm0 (massL2_nonneg h) hb hd' h2 (by
      intro t
      have ha : massL2 (perturb f h t) = 1+t^2*massL2 h := by
        have hq := massL2_add_amplitude_quadratic hf'.l2 hh.l2 t
        change massL2 (perturb f h t) = massL2 f + 2*t*dot f h + t^2*massL2 h at hq
        rwa [hg.1.moment_two,hd,mul_zero,add_zero] at hq
      have hA : 0 < massL2 (perturb f h t) := by
        rw [ha]
        have := massL2_nonneg h
        positivity
      have hc := logGauge hn hm0 hu hg (g:=perturb f h t) (hf'.add (hh.scale t)) hA
      rw [ha,energy_expand hn hm0 hu hf' hh t] at hc
      exact hc)
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hm2 := sub_pos.mpr hu
  dsimp only
  field_simp
  linarith only [he]

end TF45
end UnitConjecturesTfcTf045Hessian

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.Tangent (Apache-2.0).
section UnitConjecturesTfcTf045Tangent
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 Dot042

noncomputable section
namespace TF45
variable {N : ℕ} {m : ℝ} {f h : Profile N}

def lam (N : ℕ) (m : ℝ) := m/((N:ℝ)*(2-m))
def jac (m : ℝ) (f : Profile N) (x : TfcTf000.Space N) :=
  criticalForm f-lam N m+lam N m*(m-1)*f x^(m-2)

theorem jacInt (hh : MemLp h 2 volume)
    (hi : Integrable (fun x => f x^(m-2)*h x^2) volume) :
    Integrable (fun x => jac m f x*h x^2) volume := by
  apply ((hh.integrable_sq.const_mul (criticalForm f-lam N m)).add
    (hi.const_mul (lam N m*(m-1)))).congr
  filter_upwards with x
  simp only [Pi.add_apply,jac,add_mul,mul_assoc]

theorem jacExpand (hh : MemLp h 2 volume)
    (hi : Integrable (fun x => f x^(m-2)*h x^2) volume) :
    (∫ x, jac m f x*h x^2) = (criticalForm f-lam N m)*massL2 h +
      lam N m*(m-1)*(∫ x, f x^(m-2)*h x^2) := by
  have h2 : massL2 h = ∫ x, h x^2 := by simp only [massL2,sq_abs,lebesgue]
  rw [h2,← integral_const_mul,← integral_const_mul,← integral_add
    (hh.integrable_sq.const_mul _) (hi.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [jac,add_mul,mul_assoc]

theorem ofJacInt (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hh : MemLp h 2 volume) (hi : Integrable (fun x => jac m f x*h x^2) volume) :
    Integrable (fun x => f x^(m-2)*h x^2) volume := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hm0 := zero_lt_one.trans hm
  have hc : 0 < lam N m*(m-1) := mul_pos (div_pos hm0
    (mul_pos hn0 (sub_pos.mpr hu))) (sub_pos.mpr hm)
  apply ((hi.sub (hh.integrable_sq.const_mul (criticalForm f-lam N m))).div_const
    (lam N m*(m-1))).congr
  filter_upwards with x
  simp only [jac,Pi.sub_apply]
  rw [div_eq_iff hc.ne']
  ring

theorem jacDomain (hm : 1 < m) (hu : m < 2) (hf : Domain m f)
    (hp : ∀ᵐ x ∂volume, 0 < f x) (hh : MemLp h 2 volume) (hh' : FiniteNearForm h)
    (hi : Integrable (fun x => f x^(m-2)*h x^2) volume) : Domain m h := by
  have hm0 := zero_lt_one.trans hm
  refine ⟨?_,hh,hh'⟩
  apply (integrable_norm_rpow_iff hh.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hm0).ne' ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hm0.le]
  have hf' : Integrable (fun x => |f x|^m) volume := finite_power_integrable hm0 hf.lm
  apply (hf'.add hi).mono' (hh.aemeasurable.norm.pow_const m).aestronglyMeasurable
  filter_upwards [hp] with x hx
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) m),
    abs_of_pos hx]
  rcases le_or_gt |h x| (f x) with hle|hlt
  · exact (rpow_le_rpow (abs_nonneg _) hle hm0.le).trans
      (le_add_of_nonneg_right (by positivity))
  have hy := hx.trans hlt
  apply le_add_of_nonneg_of_le (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_nonpos hx hlt.le (sub_nonpos.mpr hu.le)) (sq_nonneg _))
  rw [rpow_sub hy,rpow_two,sq_abs]
  exact le_of_eq (div_mul_cancel₀ _ (sq_pos_of_ne_zero (abs_pos.mp hy)).ne').symm

theorem tangent (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hp : ∀ᵐ x ∂volume, 0 < f x)
    (hh : MemLp h 2 volume) (hh' : FiniteNearForm h)
    (hi : Integrable (fun x => jac m f x*h x^2) volume) (hd : dot f h = 0) :
    Domain m h ∧ criticalForm h ≤ (∫ x, jac m f x*h x^2) ∧
      (criticalForm h = (∫ x, jac m f x*h x^2) →
        testPair m f h = 0 ∧ mixed f h = 0) := by
  have hm0 := zero_lt_one.trans hm
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hw := ofJacInt hn hm hu hh hi
  have hd' := jacDomain hm hu (domain_max hn hm0 hu hf).2 hp hh hh' hw
  have hc : 0 < m*lam N m := mul_pos hm0 (div_pos hm0 (mul_pos hn0 (sub_pos.mpr hu)))
  have he : m*lam N m*(testPair m f h)^2 ≤ (∫ x, jac m f x*h x^2)-criticalForm h := by
    rw [jacExpand hh hw]
    exact hessian hn hm hu hf hd' hd hp hw
  refine ⟨hd', sub_nonneg.mp ((mul_nonneg hc.le (sq_nonneg _)).trans he), fun eq => ?_⟩
  rw [← eq,sub_self] at he
  have hz : testPair m f h = 0 := by
    by_contra hne
    exact (mul_pos hc (sq_pos_of_ne_zero hne)).not_ge he
  have ee := Dot042.euler hn hm hu hf hd'
  rw [hd,hz,mul_zero,sub_zero,sub_zero,mul_zero] at ee
  exact ⟨hz,(mul_eq_zero.mp ee).resolve_left hn0.ne'⟩

theorem jacSelf (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hp : ∀ᵐ x ∂volume, 0 < f x) :
    (∫ x, jac m f x*f x^2) = criticalForm f-lam N m*(2-m) := by
  have hm0 := zero_lt_one.trans hm
  obtain ⟨hg,hf'⟩ := domain_max hn hm0 hu hf
  have he : (fun x => f x^(m-2)*f x^2) =ᵐ[volume] absPow m f := by
    filter_upwards [hp] with x hx
    simp only [absPow,abs_of_pos hx,rpow_sub hx,rpow_two,div_mul_cancel₀ _ (sq_pos_of_pos hx).ne']
  rw [jacExpand hf'.l2 ((finite_power_integrable hm0 hf'.lm).congr he.symm),
    integral_congr_ae he, hg.1.moment_two]
  have h1 : (∫ x, absPow m f x) = 1 := hg.1.moment_m
  rw [h1]
  ring

end TF45
end
end UnitConjecturesTfcTf045Tangent
