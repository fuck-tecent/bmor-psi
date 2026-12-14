import Conjectures.Tfc.Tf074.Tf000Group1
import Conjectures.Tfc.Tf074.Tf000Group3
import Conjectures.Tfc.Tf074.Tf001Group1
import Conjectures.Tfc.Tf074.Tf001Group2
import Conjectures.Tfc.Tf074.Tf004Group1
import Conjectures.Tfc.Tf074.Tf039Group1
import Conjectures.Tfc.Tf074.Tf039Group5
import Mathlib
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf024 by team109 (ba3104d23), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf024.MomentBalance
section
open Filter
open scoped Topology
namespace HardCap
theorem finite_balance {n a p q A B D : ℝ} (hq : 0 < q) (hp : 0 < p)
    (hgap : 2*n*p < (n+a)*q)
    (hE : D = A+B) (hP : n*(A/2+B/q)=(n+a)*D/(2*p)) :
    B = (n*(p-1)-a)/(n+a-2*n*p/q)*A := by
  have hn : n+a-2*n*p/q ≠ 0 := by
    have hh := (div_lt_iff₀ hq).2 hgap
    linarith
  field_simp [hq.ne',hp.ne'] at hP
  rw [div_mul_eq_mul_div,eq_div_iff hn]
  field_simp [hq.ne']
  rw [hE] at hP
  linear_combination -hP
theorem balance_limit {n a p : ℝ} (hna : 0 < n+a) {q A B : ℕ → ℝ} {v : ℝ}
    (hq : Tendsto q atTop atTop) (hA : Tendsto A atTop (𝓝 v))
    (h : ∀ j, B j = (n*(p-1)-a)/(n+a-2*n*p/q j)*A j) :
    Tendsto B atTop (𝓝 ((n*(p-1)-a)/(n+a)*v)) := by
  have hz : Tendsto (fun j => 2*n*p/q j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hq
  simp_rw [funext h]
  convert ((tendsto_const_nhds (x := n*(p-1)-a)).div
    ((tendsto_const_nhds (x := n+a)).sub hz) (by simpa using hna.ne')).mul hA using 1 <;> simp
end HardCap
end

-- Conjectures.Tfc.Tf024.EulerTest
section
open MeasureTheory
namespace HardCap
theorem mul_pred_pow {x r : ℝ} (hx : 0 ≤ x) (hr : 1 < r) : x * x ^ (r-1) = x ^ r := by
  rcases hx.eq_or_lt with h | h
  · subst x
    rw [zero_mul, Real.zero_rpow (by linarith)]
  · conv_lhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add h]
    congr 1
    ring
theorem integral_euler {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {u V : X → ℝ}
    (hn : ∀ᵐ x ∂μ, 0 ≤ u x)
    (h2 : Integrable (fun x => |u x|^2) μ) (hb : Integrable (fun x => |u x|^q) μ)
    (he : ∀ᵐ x ∂μ, u x+(u x)^(q-1)=V x*(u x)^(p-1)) :
    (∫ x, V x*|u x|^p ∂μ)=(∫ x, |u x|^2 ∂μ)+(∫ x, |u x|^q ∂μ) := by
  rw [← integral_add h2 hb]
  apply integral_congr_ae
  filter_upwards [hn,he] with x hx heq
  simp only [abs_of_nonneg hx]
  have hz := congrArg (fun z : ℝ => u x*z) heq
  rw [mul_add,mul_left_comm (u x) (V x),mul_pred_pow hx hp,mul_pred_pow hx hq] at hz
  simpa only [pow_two] using hz.symm
end HardCap
end

-- Conjectures.Tfc.Tf024.EnergyUpper
section
namespace HardCap
theorem bound_mass_energy {n a p q A B D e : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hp : 0 < p) (hq : 0 < q) (hB : 0 ≤ B)
    (hP : n*(A/2+B/q)=(n+a)*D/(2*p))
    (hE : A/2+B/q-D/(2*p) ≤ e) :
    A ≤ 2*(n+a)/a*e := by
  have hcost : a*(A/2+B/q) ≤ (n+a)*e := by
    have h := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ n+a)
    rw [mul_sub,mul_div_assoc',← hP] at h
    linarith
  have : 0 ≤ a*(B/q) := mul_nonneg ha.le (div_nonneg hB hq.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith
end HardCap
end

-- Conjectures.Tfc.Tf024.GroundBalance
section
namespace HardCap
open TfcTf000 MeasureTheory
theorem ground_moment_eq {a : Parameters} {u : Profile a.N} (h : IsGroundState a u)
    (hp : 1 < a.p) (hq : 1 < a.q) :
    interaction a u = massL2 u + localLq a.q u := by
  have hs := h.isSolution
  apply integral_euler hp hq hs.2.1 _ _ hs.2.2.2
  · simpa only [Real.norm_eq_abs] using hs.1.1.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  · have hq0 : 0 < a.q := by linarith
    have hh := hs.1.2.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hq0.le,Real.norm_eq_abs] using hh
theorem ground_moment_ratio {a : Parameters} {u : Profile a.N} (h : IsGroundState a u)
    (hp : 1 < a.p) (hq : 1 < a.q) :
    localLq a.q u = ((a.N:ℝ)*(a.p-1)-a.alpha)/((a.N:ℝ)+a.alpha-2*a.N*a.p/a.q)*massL2 u := by
  have hna : 0 < (a.N:ℝ)+a.alpha := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) h.1.2.1
  have gap := (div_lt_iff₀ hna).mp h.1.2.2.2.2
  apply finite_balance (by linarith) (by linarith) (by simpa only [mul_comm a.q] using gap)
    (ground_moment_eq h hp hq)
  have pp := sub_eq_zero.mp h.2.2.1.2.2
  change (a.N:ℝ)*massL2 u/2+(a.N:ℝ)*localLq a.q u/a.q = _ at pp
  simpa only [mul_add, ← mul_div_assoc] using pp
end HardCap
end

-- Conjectures.Tfc.Tf024.CappedRecovery
section
open MeasureTheory Filter TfcTf000
open scoped Topology
namespace HardCap
theorem capped_power {N : ℕ} {w : Profile N} (hw : MemLp w 2 (lebesgue N))
    (hc : ∀ᵐ x ∂lebesgue N, |w x|≤1) {q : ℝ} (hq : 2≤q) :
    MemLp w (ENNReal.ofReal q) (lebesgue N) ∧ localLq q w ≤ massL2 w := by
  have hq0 : 0<q := by linarith
  have hi := hw.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hb : ∀ᵐ x ∂lebesgue N, ‖w x‖^q≤‖w x‖^2 := hc.mono fun x hx => by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (w x)) hx (by norm_num : (0:ℝ)≤2) hq
  have hI : Integrable (fun x => ‖w x‖^q) (lebesgue N) :=
    hi.mono' ((hw.aestronglyMeasurable.aemeasurable.norm.pow_const q).aestronglyMeasurable)
      (hb.mono fun x hx => by simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (w x)) q)] using hx)
  refine ⟨(integrable_norm_rpow_iff hw.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top).1
    (by simpa [ENNReal.toReal_ofReal hq0.le] using hI),integral_mono_ae hI hi hb⟩

theorem restored_limit {n α p A D : ℝ} (hn : 0<n) (ha : 0<α) (hp : 0<p) (hA : 0<A)
    (hb : n*A/2-(n+α)*D/(2*p)=0) {C : ℕ → ℝ} (hC : Tendsto C atTop (𝓝 (A/2))) :
    Tendsto (fun j => Restoration.restoredEnergy n α p (C j) D) atTop (𝓝 (A/2-D/(2*p))) := by
  have hs := add_pos hn ha
  have hp' : 2*p≠0 := by positivity
  have he : n*A/2*(2*p)=(n+α)*D := (eq_div_iff hp').mp (sub_eq_zero.mp hb)
  have hD : 0<D := pos_of_mul_pos_right (he ▸ (mul_pos (div_pos (mul_pos hn hA) two_pos) (mul_pos two_pos hp))) hs.le
  have hratio : Restoration.restoringRatio n α p (A/2) D=1 := by
    apply (div_eq_one_iff_eq (mul_pos hs hD).ne').2
    linarith only [he]
  have hl : Tendsto (fun j => Restoration.restoringRatio n α p (C j) D) atTop (𝓝 1) := by
    rw [←hratio]
    exact (hC.const_mul _).div_const _
  have hh := ((hC.const_mul (α/(n+α))).mul (hl.rpow_const (p:=n/α) (Or.inl one_ne_zero)))
  have hlast : α/(n+α)*(A/2)=A/2-D/(2*p) := by
    field_simp [hs.ne',hp.ne']; nlinarith only [he]
  simpa only [Restoration.restoredEnergy,Real.one_rpow,mul_one,hlast] using hh
end HardCap
end

-- Conjectures.Tfc.Tf024.LimitMinimality
section
open MeasureTheory Filter TfcTf000
open scoped Topology
namespace HardCap
theorem limit_minimality {N : ℕ} {α p : ℝ} {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j)) {e : ℝ}
    (he : Tendsto (fun j => energy ⟨N,α,p,q j⟩ (v j)) atTop (𝓝 e))
    {w : Profile N} (hw : MemLp w 2 (lebesgue N)) (hc : ∀ᵐ x ∂lebesgue N, |w x|≤1)
    (hnz : NonzeroAE w) (hbal : (N:ℝ)*massL2 w/2-((N:ℝ)+α)*interaction ⟨N,α,p,0⟩ w/(2*p)=0) :
    e ≤ massL2 w/2-interaction ⟨N,α,p,0⟩ w/(2*p) := by
  let D := interaction ⟨N,α,p,0⟩ w
  have hh := (hg 0).isAdmissible
  have hn : 0<(N:ℝ) := by exact_mod_cast hh.N_pos
  have ha : 0<α := hh.alpha_pos
  have hp : 0<p := hh.p_pos
  have hp' : 2*p≠0 := by positivity
  have hs := add_pos hn ha
  have had : AdmissibleFunction ⟨N,α,p,2⟩ w := ⟨hw,(capped_power hw hc (le_refl (2:ℝ))).1⟩
  have hA := had.massL2_pos hnz
  have hb : (N:ℝ)*massL2 w/2*(2*p)=((N:ℝ)+α)*D := (eq_div_iff hp').mp (sub_eq_zero.mp hbal)
  have hD : 0<D := pos_of_mul_pos_right (hb ▸ (mul_pos (div_pos (mul_pos hn hA) two_pos) (mul_pos two_pos hp))) hs.le
  have ht : Tendsto (fun j => localLq (q j) w/q j) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ ((tendsto_const_nhds (x:=massL2 w)).div_atTop hq)
    · filter_upwards [hq.eventually_ge_atTop 2] with j hj
      exact div_nonneg (localLq_nonneg _ _) (by linarith)
    · filter_upwards [hq.eventually_ge_atTop 2] with j hj
      exact div_le_div_of_nonneg_right (capped_power hw hc hj).2 (by linarith)
  have hl : Tendsto (fun j => localEnergy ⟨N,α,p,q j⟩ w) atTop (𝓝 (massL2 w/2)) := by
    simpa only [localEnergy,add_zero] using ht.const_add (massL2 w/2)
  apply le_of_tendsto_of_tendsto he (restored_limit hn ha hp hA hbal hl)
  filter_upwards [hq.eventually_ge_atTop 2] with j hj
  have hw' : AdmissibleFunction ⟨N,α,p,q j⟩ w := ⟨hw,(capped_power hw hc hj).1⟩
  exact ground_le_restored_energy (hg j) w hw' hnz (hw'.localEnergy_pos (hg j).isAdmissible hnz) hD
end HardCap
end

-- Conjectures.Tfc.Tf024.BallComparison
section
namespace HardCap
open TfcTf000 AlphaZero Restoration
noncomputable def trialBound (N : ℕ) (a p : ℝ) := restoredEnergy N a p 1
  (interaction ⟨N,a,p,2⟩ (ballTrial N))
theorem trial_energy_bound {a : Parameters} {u : Profile a.N} (hu : IsGroundState a u)
    (hq : 2 ≤ a.q) : energy a u ≤ trialBound a.N a.alpha a.p := by
  have ha := hu.isAdmissible
  have hn : 0 < (a.N:ℝ) := by exact_mod_cast ha.N_pos
  have hα := ha.alpha_pos
  have hp := ha.p_pos
  have hq0 : 0 < a.q := by linarith
  let w := ballTrial a.N
  have hD : 0 < interaction a w := (ballTrial_admissible a).interaction_pos ha (ballTrial_nonzero ha.1)
  have hcost : localEnergy a w = 1/2+1/a.q := by
    simp [w,localEnergy,ballTrial_massL2 ha.1,ballTrial_localLq ha.1 hq0]
  have hC : 0 < localEnergy a w := by rw [hcost]; positivity
  have hC1 : localEnergy a w ≤ 1 := by
    rw [hcost]; have hh := (div_le_iff₀ hq0).2 (show 1 ≤ (1/2:ℝ)*a.q by linarith); linarith
  apply (ground_le_restored_energy hu w (ballTrial_admissible a) (ballTrial_nonzero ha.1) hC hD).trans
  change restoredEnergy _ _ _ _ (interaction a w) ≤ restoredEnergy _ _ _ 1 (interaction a w)
  have hbase := restoringRatio_pos hn hα hp hC hD
  have hscale : restoringRatio a.N a.alpha a.p (localEnergy a w) (interaction a w) ≤
      restoringRatio a.N a.alpha a.p 1 (interaction a w) := by
    unfold restoringRatio
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC1 (by positivity)) (by positivity)
  unfold restoredEnergy
  apply mul_le_mul _ (Real.rpow_le_rpow hbase.le hscale (by positivity)) (Real.rpow_nonneg hbase.le _) (by positivity)
  exact mul_le_mul_of_nonneg_left hC1 (by positivity)
end HardCap
end

-- Conjectures.Tfc.Tf024.UniformMoments
section
namespace HardCap
open TfcTf000
noncomputable def momentBound (N : ℕ) (α p : ℝ) := (2*p*N/α)*trialBound N α p
theorem ground_uniform_moments {a : Parameters} {u : Profile a.N} (hu : IsGroundState a u)
    (hp : 1<a.p) (hq : 2≤a.q) :
    massL2 u+localLq a.q u ≤ momentBound a.N a.alpha a.p := by
  have ha := hu.isAdmissible.alpha_pos
  have hp0 : 0<a.p := by linarith
  have pp := hu.2.2.1.2.2
  rw [pohozaev_eq_localEnergy] at pp
  have id : interaction a u = (2*a.p*a.N/a.alpha)*energy a u := by
    rw [energy_eq_localEnergy,div_mul_eq_mul_div,eq_div_iff ha.ne']
    field_simp [hp0.ne'] at pp ⊢
    linear_combination -pp
  rw [← ground_moment_eq hu hp (by linarith),id]
  exact mul_le_mul_of_nonneg_left (trial_energy_bound hu hq) (by positivity)
end HardCap
end

-- Conjectures.Tfc.Tf024.InitialDecay
section
open TfcTf000 MeasureTheory Filter Set RadialBoundary
namespace HardCap
theorem starting_decay {a : Parameters} {u : Profile a.N} (h : IsGroundState a u)
    (hp : 1<a.p) (hq : 2 ≤ a.q) (w : WeakRadialWitness u) :
    let C := 1+|momentBound a.N a.alpha a.p / AlphaZero.unitVolume a.N|
    ∀ᵐ x ∂lebesgue a.N, x≠0 → u x ≤ C*‖x‖^(-((a.N:ℝ)/2)) := by
  intro C
  have hN := h.isAdmissible.1
  have hB := ground_uniform_moments h hp hq
  have hmass : massL2 u ≤ momentBound a.N a.alpha a.p :=
    (le_add_of_nonneg_right (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg (u x)) a.q))).trans hB
  have hm : MemLp u (ENNReal.ofReal 2) (lebesgue a.N) := by simpa using h.isSolution.1.1
  filter_upwards [w.ae_eq] with x hx hne
  let R := ‖x‖
  have hR : 0<R := norm_pos_iff.mpr hne
  have hrad := CriticalProfile.radial_power_integral_bound hN (by norm_num : (0:ℝ)<2) hR hm
    w.antitone w.nonnegative (OriginalRearrangement.weakRadialWitness_ae_radialRepresentative hN w)
  rw [CriticalProfile.ball_real_eq hR,Real.rpow_two] at hrad
  have hq2 : localLq 2 u=massL2 u := by simp [localLq,massL2,absPow,Real.rpow_two]
  rw [hq2] at hrad
  let t := R^((a.N:ℝ)/2)
  have ht : 0<t := Real.rpow_pos_of_pos hR _
  have he : t^2=R^a.N := by
    dsimp [t]; rw [← Real.rpow_two,←Real.rpow_mul hR.le,div_mul_cancel₀ _ (by norm_num : (2:ℝ)≠0),Real.rpow_natCast]
  have hh : (w.radial R*t)^2 ≤ momentBound a.N a.alpha a.p/AlphaZero.unitVolume a.N := by
    apply (le_div_iff₀ (AlphaZero.unitVolume_pos a.N)).2
    rw [mul_pow,he,mul_assoc]; exact hrad.trans hmass
  have hmul : w.radial R*t ≤ C := by
    dsimp [C]
    nlinarith [sq_nonneg (w.radial R*t-1),le_abs_self (momentBound a.N a.alpha a.p/AlphaZero.unitVolume a.N),
      abs_nonneg (momentBound a.N a.alpha a.p/AlphaZero.unitVolume a.N)]
  rw [hx,Real.rpow_neg (norm_nonneg _),← div_eq_mul_inv]
  exact (le_div_iff₀ ht).2 hmul
end HardCap
end

-- Conjectures.Tfc.Tf024.DecayIteration
section
namespace HardCap
theorem reach_integrable {n a p : ℝ} (hn : 0 < n) (ha : 0 < a) (han : a < n)
    (hpa : 1+a/n < p) (hp2 : p < 2) (P : ℝ → Prop) (initial : P (n/2))
    (step : ∀ b d : ℝ, P b → a < d → d < n → d ≤ p*b → P ((d-a)/(2-p))) :
    ∃ b : ℝ, n < p*b ∧ P b := by
  have hp : 1<p := by linarith [div_pos ha hn]
  have hp0 : 0<p := by linarith
  have hden := sub_pos.mpr hp2
  have hgain : 0<n*(p-1)-a := by
    have h := (div_lt_iff₀ hn).mp (show a/n<p-1 by linarith)
    nlinarith
  have hgap : 0<n-a-(2-p)*(n/p) := by
    rw [← mul_div_assoc,sub_pos,div_lt_iff₀ hp0]
    nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr han)]
  let δ := min (n*(p-1)-a) (n-a-(2-p)*(n/p))/(2*(2-p))
  have hδ : 0<δ := div_pos (lt_min hgain hgap) (mul_pos two_pos hden)
  have hδ1 : (2-p)*δ < n*(p-1)-a := by
    have H : δ*(2*(2-p)) ≤ n*(p-1)-a := by
      dsimp [δ]; rw [div_mul_cancel₀ _ (mul_pos two_pos hden).ne']; exact min_le_left _ _
    nlinarith [mul_pos hden hδ]
  have hδ2 : (2-p)*δ < n-a-(2-p)*(n/p) := by
    have H : δ*(2*(2-p)) ≤ n-a-(2-p)*(n/p) := by
      dsimp [δ]; rw [div_mul_cancel₀ _ (mul_pos two_pos hden).ne']; exact min_le_right _ _
    nlinarith [mul_pos hden hδ]
  by_contra! no
  have iter (i : ℕ) : P (n/2+i*δ) := by
    induction i with
    | zero => simpa using initial
    | succ i ih =>
      let b := n/2+(i:ℝ)*δ
      have hlo : n/2≤b := by dsimp [b]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ.le)
      have hhi : b≤n/p := by
        apply (le_div_iff₀ hp0).2
        by_contra! HH
        exact no b (by linarith) ih
      let d := a+(2-p)*(b+δ)
      have hda : a<d := by dsimp [d]; nlinarith [mul_pos hden (show 0<b+δ by linarith)]
      have hdn : d<n := by dsimp [d]; nlinarith [mul_le_mul_of_nonneg_left hhi hden.le]
      have hdb : d≤p*b := by dsimp [d]; nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hp).le]
      have H := step b d ih hda hdn hdb
      have eqn : (d-a)/(2-p)=n/2+(i.succ:ℝ)*δ := by dsimp [d,b]; push_cast; field_simp [hden.ne']; ring
      rwa [eqn] at H
  obtain ⟨i,hi⟩ := exists_nat_gt ((n/p)/δ)
  have hb := (div_lt_iff₀ hδ).mp hi
  exact no _ (by nlinarith [(div_lt_iff₀ hp0).mp (show n/p<n/2+(i:ℝ)*δ by linarith)]) (iter i)
end HardCap
end

-- Conjectures.Tfc.Tf024.PowerWeights
section
namespace HardCap
open TfcTf000 MeasureTheory Set Filter
noncomputable def innerWeight {N : ℕ} (d R : ℝ) : Profile N :=
  (Metric.ball (0:Space N) R).indicator (fun x => ‖x‖^(-d))
noncomputable def outerWeight {N : ℕ} (d : ℝ) : Profile N :=
  fun x => (Ici (1:ℝ)).indicator (fun y => y^(-d)) ‖x‖
theorem inner_weight_integrable {N : ℕ} (hn : 1≤N) {d : ℝ} (hd : d<N) (R : ℝ) :
    Integrable (innerWeight (N := N) d R) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  apply IntegrableOn.integrable_indicator _ measurableSet_ball
  apply integrableOn_ball_of_norm_le_rpow (by simpa [Space] using hn)
    (by simpa [Space] using hd) (C := 1) _ (measurable_norm.pow measurable_const).aestronglyMeasurable
  filter_upwards [] with x
  simp [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
theorem outer_weight_integrable {N : ℕ} (hn : 1≤N) {d : ℝ} (hd : (N:ℝ)<d) :
    Integrable (outerWeight (N := N) d) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let f := (Ici (1:ℝ)).indicator (fun y => y^(-d))
  have htail : IntegrableOn (fun y : ℝ => y^((N:ℝ)-1+(-d))) (Ici 1) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
  have hi := htail.integrable_indicator measurableSet_Ici
  have hweighted : IntegrableOn (fun y : ℝ => y^(N-1)*f y) (Ioi 0) volume := by
    apply hi.integrableOn.congr_fun _ measurableSet_Ioi
    intro y hy
    by_cases hy1 : y ∈ Ici (1:ℝ)
    · simp only [f,indicator_of_mem hy1]
      rw [← Real.rpow_natCast y (N-1),Nat.cast_sub hn,Nat.cast_one,Real.rpow_add (mem_Ioi.mp hy)]
    · simp [f,indicator_of_notMem hy1]
  exact (integrable_fun_norm_addHaar (lebesgue N)).2 (by simpa [Space,smul_eq_mul] using hweighted)
end HardCap
end

-- Conjectures.Tfc.Tf024.UnitMajorant
section
open TfcTf000 MeasureTheory Set
namespace HardCap
theorem inner_nonneg {N : ℕ} (d R : ℝ) (x : Space N) : 0 ≤ innerWeight d R x :=
  Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg y) _) _
theorem outer_nonneg {N : ℕ} (d : ℝ) (x : Space N) : 0 ≤ outerWeight d x :=
  Set.indicator_nonneg (fun y (hy : 1 ≤ y) => Real.rpow_nonneg (by linarith) _) _
theorem unit_power_majorant {N : ℕ} {e : Space N} (he : ‖e‖=1) {k d : ℝ}
    (hk : 0 < k) (hd : 0 < d) (y : Space N) :
    ‖e-y‖^(-k)*‖y‖^(-d) ≤ (1/2:ℝ)^(-k)*innerWeight d (1/2) y+
      (1/2:ℝ)^(-d)*innerWeight k 3 (e-y)+(1/2:ℝ)^(-k)*outerWeight (k+d) y := by
  let A := (1/2:ℝ)^(-k)
  let B := (1/2:ℝ)^(-d)
  have ha : 0 ≤ A := by positivity
  have hb : 0 ≤ B := by positivity
  have hn₁ := mul_nonneg ha (inner_nonneg d (1/2) y)
  have hn₂ := mul_nonneg hb (inner_nonneg k 3 (e-y))
  have hn₃ := mul_nonneg ha (outer_nonneg (k+d) y)
  change _ ≤ A*_+B*_+A*_
  have hh : 1 ≤ ‖e-y‖+‖y‖ := by simpa [he] using norm_add_le (e-y) y
  have hh' : ‖y‖ ≤ 1+‖e-y‖ := by simpa [he] using norm_sub_le e (e-y)
  by_cases hsmall : ‖y‖ < 1/2
  · have hdist : (1/2:ℝ) ≤ ‖e-y‖ := by linarith
    have hn := Real.rpow_le_rpow_of_nonpos (by norm_num : 0 < (1/2:ℝ)) hdist (by linarith : -k ≤ 0)
    have hm : y∈Metric.ball 0 (1/2:ℝ) := by simpa using hsmall
    have hweight : innerWeight d (1/2) y=‖y‖^(-d) := indicator_of_mem hm _
    have hh₁ := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (norm_nonneg y) (-d))
    change _ ≤ A*_ at hh₁
    rw [hweight]
    linarith
  · by_cases hclose : ‖e-y‖ < 3
    · have hn := Real.rpow_le_rpow_of_nonpos (by norm_num : 0 < (1/2:ℝ)) (le_of_not_gt hsmall) (by linarith : -d ≤ 0)
      have hm : e-y∈Metric.ball 0 (3:ℝ) := by simpa using hclose
      have hweight : innerWeight k 3 (e-y)=‖e-y‖^(-k) := indicator_of_mem hm _
      have hh₂ := mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg (norm_nonneg (e-y)) (-k))
      change _ ≤ _*B at hh₂
      rw [hweight]
      rw [mul_comm _ B] at hh₂
      linarith
    · have hh₃ : ‖e-y‖ ≤ 1+‖y‖ := by simpa [he] using norm_sub_le e y
      have hy : 1 ≤ ‖y‖ := by linarith
      have hy0 : 0 < ‖y‖ := by linarith
      have hs : (1/2:ℝ)*‖y‖ ≤ ‖e-y‖ := by linarith
      have hn := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1/2:ℝ)*‖y‖) hs (by linarith : -k ≤ 0)
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at hn
      have eqw : outerWeight (k+d) y=‖y‖^(-(k+d)) := indicator_of_mem hy _
      have hh₄ := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (norm_nonneg y) (-d))
      change _ ≤ A*_*_ at hh₄
      rw [mul_assoc,← Real.rpow_add hy0,← neg_add,← eqw] at hh₄
      linarith
end HardCap
end

-- Conjectures.Tfc.Tf024.UnitIntegral
section
open MeasureTheory TfcTf000
namespace HardCap
noncomputable def powerRow {N : ℕ} (k d : ℝ) (e y : Space N) := ‖e-y‖^(-k)*‖y‖^(-d)
noncomputable def massMajorant (N : ℕ) (k d : ℝ) :=
  (1/2:ℝ)^(-k)*(∫ y : Space N, innerWeight d (1/2) y) +
  (1/2:ℝ)^(-d)*(∫ y : Space N, innerWeight k 3 y) +
  (1/2:ℝ)^(-k)*(∫ y : Space N, outerWeight (k+d) y)
theorem unit_row_integral {N : ℕ} (hn : 1 ≤ N) {k d : ℝ} (hk : 0 < k) (hd : 0 < d)
    (hkN : k < N) (hdN : d < N) (ht : (N:ℝ) < k+d) {e : Space N} (he : ‖e‖=1) :
    Integrable (powerRow k d e) volume ∧ (∫ y, powerRow k d e y) ≤ massMajorant N k d := by
  have h₁ := inner_weight_integrable hn hdN (1/2)
  have h₂ := inner_weight_integrable hn hkN 3
  have h₃ := outer_weight_integrable hn ht
  have h₂' : Integrable (fun y => innerWeight k 3 (e-y)) volume :=
    (Measure.measurePreserving_sub_left volume e).integrable_comp_of_integrable (g := innerWeight k 3) h₂
  let A := (1/2:ℝ)^(-k)
  let B := (1/2:ℝ)^(-d)
  have all := ((h₁.const_mul A).add (h₂'.const_mul B)).add (h₃.const_mul A)
  have hi : Integrable (powerRow k d e) volume := by
    apply all.mono' (((measurable_const.sub measurable_id).norm.pow_const (-k)).mul
      (measurable_norm.pow_const (-d))).aestronglyMeasurable
    apply ae_of_all
    intro y
    change ‖powerRow k d e y‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ powerRow k d e y from
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))]
    exact unit_power_majorant he hk hd y
  refine ⟨hi,(integral_mono hi all (unit_power_majorant he hk hd)).trans_eq ?_⟩
  change (∫ y : Space N, (A*innerWeight d (1/2) y+B*innerWeight k 3 (e-y))+A*outerWeight (k+d) y) = _
  have ha : Integrable (fun y : Space N => A*innerWeight d (1/2) y) volume := h₁.const_mul A
  have hb : Integrable (fun y : Space N => B*innerWeight k 3 (e-y)) volume := h₂'.const_mul B
  have hc : Integrable (fun y : Space N => A*outerWeight (k+d) y) volume := h₃.const_mul A
  have hab : Integrable (fun y : Space N => A*innerWeight d (1/2) y + B*innerWeight k 3 (e-y)) volume := ha.add hb
  rw [integral_add hab hc,
    integral_add ha hb,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub_left_eq_self (innerWeight k 3) volume e]
  rfl
end HardCap
end

-- Conjectures.Tfc.Tf024.ScaledIntegral
section
open MeasureTheory TfcTf000
namespace HardCap
theorem power_row_scale {N : ℕ} (k d : ℝ) {R : ℝ} (hR : 0 < R) (e y : Space N) :
    powerRow k d (R • e) y = R^(-(k+d))*powerRow k d e (R⁻¹ • y) := by
  have hsub : R • e-y = R • (e-R⁻¹ • y) := by rw [smul_sub,smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
  have hy : ‖y‖ = R*‖R⁻¹ • y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),←mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
  unfold powerRow
  rw [hsub,norm_smul,Real.norm_eq_abs,abs_of_pos hR,Real.mul_rpow hR.le (norm_nonneg _)]
  conv_lhs => rhs; rw [hy,Real.mul_rpow hR.le (norm_nonneg _)]
  rw [neg_add,Real.rpow_add hR]
  ring
theorem scaled_row_integral {N : ℕ} (hn : 1 ≤ N) {k d : ℝ} (hk : 0 < k) (hd : 0 < d)
    (hkN : k < N) (hdN : d < N) (ht : (N:ℝ) < k+d) {x : Space N} (hx : x≠0) :
    Integrable (powerRow k d x) volume ∧
    (∫ y, powerRow k d x y) ≤ ‖x‖^((N:ℝ)-k-d)*massMajorant N k d := by
  let R := ‖x‖
  let e := R⁻¹ • x
  have hp : 0 < R := norm_pos_iff.mpr hx
  have he : ‖e‖=1 := by
    dsimp [e]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]; exact inv_mul_cancel₀ hp.ne'
  have hh : R • e=x := by simp [e,smul_smul,hp.ne']
  have eqn : powerRow k d x = fun y => R^(-(k+d))*powerRow k d e (R⁻¹ • y) := by
    funext y
    simpa only [hh] using power_row_scale k d hp e y
  obtain ⟨hi,hb⟩ := unit_row_integral hn hk hd hkN hdN ht he
  rw [eqn]
  refine ⟨((integrable_comp_smul_iff volume _ (inv_ne_zero hp.ne')).2 hi).const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume _ hp.le]
  have dim : Module.finrank ℝ (Space N)=N := by simp [Space]
  rw [dim,smul_eq_mul,←mul_assoc,←Real.rpow_natCast R N,←Real.rpow_add hp]
  have r : -(k+d)+(N:ℝ)=(N:ℝ)-k-d := by ring
  rw [r]
  exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hp.le _)
end HardCap
end

-- Conjectures.Tfc.Tf024.PositiveField
section
namespace HardCap
open TfcTf000 MeasureTheory SolutionRegularity
theorem field_pos {a : Parameters} {u : Profile a.N} (h : IsGroundState a u) (x : Space a.N) :
    0 < potential a u x := by
  have ha := h.isAdmissible
  obtain ⟨s,hs,hi⟩ := exists_supercritical_power ha h.isSolution
  obtain ⟨_,_,rows⟩ := potential_bounded_of_supercritical_power ha h.isSolution.1 hs hi
  letI : Nonempty (Fin a.N) := ⟨⟨0,ha.N_pos⟩⟩
  have nn (y : Space a.N) : 0 ≤ rieszKernel a.N a.alpha (x-y)*absPow a.p u y :=
    mul_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _) (Real.rpow_nonneg (abs_nonneg _) _)
  refine lt_of_le_of_ne (integral_nonneg nn) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ nn) (rows x).1).1 he.symm
  apply h.isSolution.2.2.1
  have hne : ∀ᵐ y ∂lebesgue a.N, y ≠ x := by
    simpa only [lebesgue] using (volume : Measure (Space a.N)).ae_ne x
  filter_upwards [hz,hne] with y hy hxy
  change u y = 0
  by_contra hny
  apply (mul_pos (rieszKernel_pos_of_ne_zero ha.alpha_pos ha.alpha_lt_N (sub_ne_zero.mpr hxy.symm))
    (Real.rpow_pos_of_pos (abs_pos.mpr hny) a.p)).ne' hy
end HardCap
end

-- Conjectures.Tfc.Tf024.PotentialEnvelope
section
open MeasureTheory TfcTf000 SolutionRegularity
namespace HardCap
theorem potential_from_density_power {a : Parameters} {u : Profile a.N} (h : IsGroundState a u)
    {d C : ℝ} (hd : a.alpha < d) (hdN : d < a.N) (hC : 0 ≤ C)
    (heu : ∀ᵐ y ∂lebesgue a.N, absPow a.p u y ≤ C*‖y‖^(-d))
    {x : Space a.N} (hx : x ≠ 0) :
    potential a u x ≤ (rieszConstant a.N a.alpha*C*massMajorant a.N ((a.N:ℝ)-a.alpha) d)*
      ‖x‖^(a.alpha-d) := by
  have ha := h.isAdmissible
  let k := (a.N:ℝ)-a.alpha
  have hk : 0<k := sub_pos.mpr ha.alpha_lt_N
  have hkN : k<a.N := sub_lt_self _ ha.alpha_pos
  have ht : (a.N:ℝ)<k+d := by dsimp [k]; linarith
  obtain ⟨hi,hb⟩ := scaled_row_integral ha.1 hk (ha.alpha_pos.trans hd) hkN hdN ht hx
  have hc := (rieszConstant_pos ha.alpha_pos ha.alpha_lt_N).le
  obtain ⟨s,hs,hI⟩ := exists_supercritical_power ha h.isSolution
  obtain ⟨_,_,rows⟩ := potential_bounded_of_supercritical_power ha h.isSolution.1 hs hI
  calc
    _ ≤ ∫ y, (rieszConstant a.N a.alpha*C)*powerRow k d x y ∂lebesgue a.N := by
      apply integral_mono_ae (rows x).1 (hi.const_mul _)
      filter_upwards [heu] with y hy
      rw [rieszKernel_eq_norm_rpow ha.alpha_lt_N]
      have he : a.alpha-(a.N:ℝ) = -k := by dsimp [k]; ring
      rw [he]
      exact (mul_le_mul_of_nonneg_left hy (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg _) _))).trans_eq (by unfold powerRow; ring)
    _ ≤ (rieszConstant a.N a.alpha*C)*(‖x‖^((a.N:ℝ)-k-d)*massMajorant a.N k d) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hb (mul_nonneg hc hC)
    _ = _ := by
      have he : (a.N:ℝ)-k-d=a.alpha-d := by dsimp [k]; ring
      rw [he]; ring
end HardCap
end

-- Conjectures.Tfc.Tf024.DecayStep
section
open MeasureTheory TfcTf000
namespace HardCap
theorem density_power_bound {u M C r b p d : ℝ} (hu : 0 ≤ u) (hM : u ≤ M) (hC : 0 ≤ C)
    (hr : 0 < r) (hp : 0 < p) (hd : 0 < d) (hdb : d ≤ p*b) (hub : u ≤ C*r^(-b)) :
    |u|^p ≤ max (M^p) (C^p)*r^(-d) := by
  rw [abs_of_nonneg hu]
  rcases le_total r 1 with h | h
  · have hpow : 1 ≤ r^(-d) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr h (by linarith)
    exact (Real.rpow_le_rpow hu hM hp.le).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg (hu.trans hM) _) hpow |>.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _)))
  · have hh := Real.rpow_le_rpow hu hub hp.le
    rw [Real.mul_rpow hC (Real.rpow_nonneg hr.le _),← Real.rpow_mul hr.le] at hh
    exact hh.trans (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le h (by nlinarith))
      (Real.rpow_nonneg hr.le _) (le_trans (Real.rpow_nonneg hC _) (le_max_right _ _)))
theorem pointwise_decay_gain {a : Parameters} {u : Profile a.N} (h : IsGroundState a u) {d C : ℝ}
    (hp : a.p < 2) (hd : a.alpha < d) (hdN : d < a.N) (hC : 0 ≤ C)
    (heu : ∀ᵐ y ∂lebesgue a.N, absPow a.p u y ≤ C*‖y‖^(-d)) :
    let B := max 1 (rieszConstant a.N a.alpha*C*massMajorant a.N ((a.N:ℝ)-a.alpha) d)
    ∀ᵐ x ∂lebesgue a.N, x ≠ 0 → u x ≤ B^(1/(2-a.p))*‖x‖^((a.alpha-d)/(2-a.p)) := by
  intro B
  have hB : 0 ≤ B := (zero_le_one.trans (le_max_left _ _))
  have hpos := sub_pos.mpr hp
  have he := h.isSolution.2.2.2
  filter_upwards [he,h.isSolution.2.1] with x hx hn hne
  rcases hn.eq_or_lt with hz|hz
  · rw [←hz]; positivity
  have hv := RadialBoundary.boundaryNonlinearity_of_equation hz hx
  have hb := potential_from_density_power h hd hdN hC heu hne
  have hlow : (u x)^(2-a.p) ≤ potential a u x := by
    rw [hv]; exact le_add_of_nonneg_right (Real.rpow_nonneg hz.le _)
  have H : (u x)^(2-a.p) ≤ B*‖x‖^(a.alpha-d) := hlow.trans (hb.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg (norm_nonneg _) _)))
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hz.le _) H (one_div_pos.mpr hpos).le
  rw [← Real.rpow_mul hz.le, mul_one_div_cancel hpos.ne',Real.rpow_one,Real.mul_rpow hB (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _),mul_one_div] at hh
  exact hh
end HardCap
end

-- Conjectures.Tfc.Tf024.ExponentPair
section
namespace HardCap
theorem fixed_kernel_exponents {n a p : ℝ} (hn : 0<n) (ha : 0<a) (han : a<n)
    (hpa : 1+a/n<p) (hp2 : p<2) :
    ∃ r s t v : ℝ, 1<r ∧ 1<s ∧ 1<t ∧ 1<v ∧
      1/t+1/r=1 ∧ 1/v+1/s=1 ∧ (n-a)*t<n ∧ n<(n-a)*v ∧ 2≤p*r ∧ 2≤p*s := by
  have hp1 : 1 < p := by linarith [div_pos ha hn]
  have hp : 0<p := by linarith
  have hanp : 2*a<n*p := by
    have hh : a < (p-1)*n := (div_lt_iff₀ hn).1 (by linarith)
    nlinarith
  let r := 2+n/a
  have hr : 2<r := by dsimp [r]; linarith [div_pos hn ha]
  have hr1 : 0<r-1 := by linarith
  have hr0 : 0<r := by linarith
  have har : n<a*r := by dsimp [r]; field_simp [ha.ne']; nlinarith
  have h2p : 0<2-p := by linarith
  refine ⟨r,2/p,r/(r-1),2/(2-p),by linarith,(lt_div_iff₀ hp).2 (by linarith),
    (lt_div_iff₀ hr1).2 (by linarith),(lt_div_iff₀ h2p).2 (by linarith),?_,?_,?_,?_,?_,?_⟩
  · field_simp [hr1.ne',hr0.ne']; ring
  · field_simp [hp.ne',h2p.ne']; ring
  · rw [← mul_div_assoc,div_lt_iff₀ hr1]; nlinarith
  · rw [← mul_div_assoc,lt_div_iff₀ h2p]; nlinarith
  · nlinarith [mul_pos (sub_pos.mpr hp1) hr0]
  · rw [mul_div_cancel₀ _ hp.ne']
end HardCap
end

-- Conjectures.Tfc.Tf024.UniformConvolution
section
open MeasureTheory TfcTf000
open scoped ENNReal
namespace HardCap
-- The explicit majorant in the public SolutionRegularityYoung convolution proof.
theorem explicit_convolution_bound {N : ℕ} {K rho : Profile N} {t r : ℝ}
    (ht : 1 < t) (hr : 1 < r) (hb : 1 / t + 1 / r = 1)
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N))
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N)) :
    ∀ x : Space N,
      Integrable (fun y => K (x - y) * rho y) (lebesgue N) ∧
      |∫ y, K (x - y) * rho y ∂lebesgue N| ≤ (∫ y, |K y|^t ∂lebesgue N)/t+(∫ y, |rho y|^r ∂lebesgue N)/r := by
  dsimp only [lebesgue] at hK hrho ⊢
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hconj : t.HolderConjugate r := Real.holderConjugate_iff.mpr ⟨ht, by simpa only [one_div] using hb⟩
  have hKP : Integrable (fun y => |K y| ^ t) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht0.le] using
      hK.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
  have hrP : Integrable (fun y => |rho y| ^ r) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le] using
      hrho.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr0) ENNReal.ofReal_ne_top
  let C : ℝ := (∫ y, |K y| ^ t) / t + (∫ y, |rho y| ^ r) / r
  intro x
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (Space N)) x
  have hkx : Integrable (fun y => |K (x - y)| ^ t) volume :=
    hmp.integrable_comp_of_integrable (g := fun y : Space N => |K y| ^ t) hKP
  have hmajorant : Integrable (fun y => |K (x - y)| ^ t / t + |rho y| ^ r / r) volume :=
    (hkx.div_const t).add (hrP.div_const r)
  have hprodMeas : AEStronglyMeasurable (fun y => K (x - y) * rho y) volume :=
    (hK.aestronglyMeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).mul
      hrho.aestronglyMeasurable
  have hyoung : ∀ y, ‖K (x - y) * rho y‖ ≤ |K (x - y)| ^ t / t + |rho y| ^ r / r := by
    intro y
    simpa only [Real.norm_eq_abs, abs_mul] using
      Real.young_inequality_of_nonneg (abs_nonneg (K (x - y))) (abs_nonneg (rho y)) hconj
  have hi : Integrable (fun y => K (x - y) * rho y) volume :=
    hmajorant.mono' hprodMeas (Filter.Eventually.of_forall hyoung)
  refine ⟨hi, ?_⟩
  calc
    |∫ y, K (x - y) * rho y| ≤ ∫ y, ‖K (x - y) * rho y‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => K (x - y) * rho y)
    _ ≤ ∫ y, |K (x - y)| ^ t / t + |rho y| ^ r / r :=
      integral_mono hi.norm hmajorant hyoung
    _ = C := by
      rw [integral_add (hkx.div_const t) (hrP.div_const r), integral_div, integral_div,
        integral_sub_left_eq_self (fun y => |K y| ^ t) volume x]

end HardCap
end

-- Conjectures.Tfc.Tf024.FixedPower
section
open MeasureTheory
namespace HardCap
theorem intermediate_integral_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {q s : ℝ} (hs : 2 ≤ s) (hsq : s ≤ q)
    (h₂ : Integrable (fun x => |f x|^2) μ) (hq : Integrable (fun x => |f x|^q) μ)
    (hm : AEStronglyMeasurable f μ) :
    Integrable (fun x => |f x|^s) μ ∧
    (∫ x, |f x|^s ∂μ) ≤ (∫ x, |f x|^2 ∂μ)+(∫ x, |f x|^q ∂μ) := by
  have hbound (x : X) : |f x|^s ≤ |f x|^2+|f x|^q := by
    rcases le_total |f x| 1 with h|h
    · have hh := Real.rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg (f x)) h hs
      have hsq' : |f x| ^ s ≤ |f x| ^ (2:ℝ) := by apply hh; intro _ he; linarith
      rw [Real.rpow_two] at hsq'
      linarith [Real.rpow_nonneg (abs_nonneg (f x)) q]
    · linarith [Real.rpow_le_rpow_of_exponent_le h hsq, sq_nonneg |f x|]
  have hI : Integrable (fun x => |f x|^s) μ := (h₂.add hq).mono'
    (hm.aemeasurable.abs.pow_const s).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (f x)) s)] using hbound x)
  exact ⟨hI,by rw [← integral_add h₂ hq]; exact integral_mono_ae hI (h₂.add hq) (ae_of_all _ hbound)⟩
end HardCap
end

-- Conjectures.Tfc.Tf024.OriginalPotential
section
namespace HardCap
open MeasureTheory TfcTf000 SolutionRegularity
noncomputable def kernelCost {N : ℕ} (K : Profile N) (t : ℝ) := (∫ y, |K y|^t ∂lebesgue N)/t
theorem row_from_moments {a : Parameters} {u K : Profile a.N}
    (ha : a.IsAdmissible) (hu : AdmissibleFunction a u)
    {r t B : ℝ} (hr : 1 < r) (ht : 1 < t) (hb : 1/t+1/r=1)
    (hlo : 2 ≤ a.p*r) (hhi : a.p*r ≤ a.q) (hk : MemLp K (ENNReal.ofReal t) (lebesgue a.N))
    (hB : massL2 u+localLq a.q u ≤ B) (x : Space a.N) :
    Integrable (fun y => K (x-y)*absPow a.p u y) (lebesgue a.N) ∧
    |kernelPotential K (absPow a.p u) x| ≤ kernelCost K t+B/r := by
  have hr0 := zero_lt_one.trans hr
  have hq0 : 0 < a.q := by linarith
  have h2 := hu.1.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hq := hu.2.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
  have hmid := intermediate_integral_bound hlo hhi (by simpa only [Real.norm_eq_abs] using h2)
    (by simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hq0.le] using hq) hu.1.aestronglyMeasurable
  have he (y : Space a.N) : |absPow a.p u y|^r = |u y|^(a.p*r) := by
    simp only [absPow,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),Real.rpow_mul (abs_nonneg _)]
  obtain ⟨hi,hn⟩ := explicit_convolution_bound ht hr hb hk (hu.density_memLp ha hr0 hlo hhi) x
  refine ⟨hi,hn.trans ?_⟩
  simp_rw [he]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (hmid.2.trans hB) hr0.le)
theorem original_two_rows {a : Parameters} {u : Profile a.N} (ha : a.IsAdmissible)
    (hu : AdmissibleFunction a u) {r s t v B : ℝ} (hr : 1<r) (hs : 1<s) (ht : 1<t) (hv : 1<v)
    (h1 : 1/t+1/r=1) (h2 : 1/v+1/s=1)
    (hn : ((a.N:ℝ)-a.alpha)*t<a.N) (hf : (a.N:ℝ)<((a.N:ℝ)-a.alpha)*v)
    (hrlo : 2≤a.p*r) (hrhi : a.p*r≤a.q) (hslo : 2≤a.p*s) (hshi : a.p*s≤a.q)
    (hB : massL2 u+localLq a.q u≤B) (x : Space a.N) :
    |potential a u x| ≤ (kernelCost (rieszNearKernel a.N a.alpha) t+B/r)+
      (kernelCost (rieszFarKernel a.N a.alpha) v+B/s) := by
  obtain ⟨ni,nb⟩ := row_from_moments ha hu hr ht h1 hrlo hrhi
    (rieszNearKernel_memLp ha.1 ha.alpha_pos ha.alpha_lt_N (zero_lt_one.trans ht) hn) hB x
  obtain ⟨fi,fb⟩ := row_from_moments ha hu hs hv h2 hslo hshi
    (rieszFarKernel_memLp ha.1 ha.alpha_pos ha.alpha_lt_N (zero_lt_one.trans hv) hf) hB x
  rw [potential_eq_split ni fi]
  exact (abs_add_le _ _).trans (add_le_add nb fb)
end HardCap
end

-- Conjectures.Tfc.Tf024.UniformField
section
open TfcTf000
namespace HardCap
theorem field_uniform {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) :
    ∃ Q C : ℝ, ∀ q : ℝ, Q≤q → ∀ u : Profile N,
      IsGroundState ⟨N,α,p,q⟩ u → ∀ x, |potential ⟨N,α,p,q⟩ u x|≤C := by
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp1 : 1<p := by linarith [div_pos ha hn0]
  obtain ⟨r,s,t,v,hr,hs,ht,hv,h1,h2,hnear,hfar,hlo,slo⟩ := fixed_kernel_exponents hn0 ha han hp hp2
  let B := momentBound N α p
  refine ⟨max 2 (max (p*r) (p*s)), (kernelCost (rieszNearKernel N α) t+B/r)+
    (kernelCost (rieszFarKernel N α) v+B/s),?_⟩
  intro q hq u hu x
  have h2q := (le_max_left _ _).trans hq
  have hq' := (le_max_right _ _).trans hq
  exact original_two_rows hu.isAdmissible hu.isSolution.1 hr hs ht hv h1 h2 hnear hfar hlo
    ((le_max_left _ _).trans hq') slo ((le_max_right _ _).trans hq') (ground_uniform_moments hu hp1 h2q) x
end HardCap
end

-- Conjectures.Tfc.Tf024.PointwiseCap
section
open TfcTf000 MeasureTheory Filter
open scoped Topology
namespace HardCap
theorem pow_sub_le_field {u V p q : ℝ} (hu : 0<u)
    (he : u+u^(q-1)=V*u^(p-1)) : u^(q-p) ≤ V := by
  have hmul : u^(q-p)*u^(p-1)=u^(q-1) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  apply (le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hu (p-1)) : u^(q-p) ≤ V)
  rw [hmul]
  linarith
theorem eventual_cap {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {u : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (u j)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop, ∀ᵐ x ∂lebesgue N, u j x≤1+ε := by
  obtain ⟨Q,C,hC⟩ := field_uniform hn ha han hp hp2
  intro ε hε
  have he : Tendsto (fun j => (1+ε)^(q j-p)) atTop atTop := by
    apply (tendsto_rpow_atTop_of_base_gt_one (1+ε) (by linarith : 1<1+ε)).comp
    exact tendsto_atTop.2 fun z => (hq.eventually_ge_atTop (z+p)).mono fun j hj => by linarith
  filter_upwards [hq.eventually_ge_atTop Q,hq.eventually_gt_atTop p,he.eventually_gt_atTop C] with j hj hqj hjC
  filter_upwards [(hg j).isSolution.2.2.2] with x hx
  by_contra! hgt
  have hpos : 0<u j x := by linarith
  have hb := (pow_sub_le_field hpos hx).trans ((le_abs_self _).trans (hC _ hj _ (hg j) x))
  have hh := Real.rpow_le_rpow (by linarith : 0≤1+ε) hgt.le (sub_nonneg.mpr hqj.le)
  linarith
end HardCap
end

-- Conjectures.Tfc.Tf024.UniformTail
section
open TfcTf000 MeasureTheory Filter RadialBoundary Set
namespace HardCap
def powerEnvelope {N : ℕ} (u : ℕ → Profile N) (b : ℝ) := ∃ C : ℝ, 0 ≤ C ∧
  ∀ᶠ j in atTop, ∀ᵐ x ∂lebesgue N, x≠0 → u j x ≤ C*‖x‖^(-b)
set_option maxHeartbeats 1000000 in
theorem ground_power_envelope {N : ℕ} {α p : ℝ} (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (hp : 1+α/N < p) (hp2 : p < 2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {u : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (u j))
    (hw : ∀ j, Nonempty (WeakRadialWitness (u j))) :
    ∃ b : ℝ, (N:ℝ) < p*b ∧ powerEnvelope u b := by
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp1 : 1 < p := by linarith [div_pos ha hn0]
  have hp0 : 0 < p := by linarith
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hnz : ∀ᵐ x ∂lebesgue N, x≠(0:Space N) := volume.ae_ne _
  apply reach_integrable hn0 ha han hp hp2 (powerEnvelope u)
  · refine ⟨1+|momentBound N α p/AlphaZero.unitVolume N|,by positivity,?_⟩
    filter_upwards [hq.eventually_ge_atTop 2] with j hqj
    exact starting_decay (a := ⟨N,α,p,q j⟩) (u := u j) (hg j) hp1 hqj (hw j).some
  · intro b d hb hd hdN hpb
    obtain ⟨C,hC,hbnd⟩ := hb
    let D := max ((2:ℝ)^p) (C^p)
    let B := max 1 (rieszConstant N α*D*massMajorant N ((N:ℝ)-α) d)
    have hD : 0 ≤ D := (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) p).trans (le_max_left _ _)
    have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
    refine ⟨B^(1/(2-p)),Real.rpow_nonneg hB _,?_⟩
    filter_upwards [hbnd,eventual_cap hn ha han hp hp2 hq hg 1 zero_lt_one] with j hbndj hj
    have hden : ∀ᵐ y ∂lebesgue N, absPow p (u j) y ≤ D*‖y‖^(-d) := by
      filter_upwards [hbndj,hj,(hg j).isSolution.2.1,hnz] with y hbndy hcap hnn hy
      exact density_power_bound hnn (by linarith : u j y ≤ 2) hC (norm_pos_iff.mpr hy)
        hp0 (ha.trans hd) hpb (hbndy hy)
    have hh := pointwise_decay_gain (a := ⟨N,α,p,q j⟩) (u := u j) (hg j) hp2 hd hdN hD hden
    have he : -((d-α)/(2-p))=(α-d)/(2-p) := by ring
    simpa only [he] using hh
end HardCap
end

-- Conjectures.Tfc.Tf024.IntegrableEnvelope
section
open TfcTf000 MeasureTheory Filter Set
namespace HardCap
theorem integrable_envelope {N : ℕ} {α p : ℝ} (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (hp : 1+α/N < p) (hp2 : p < 2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {u : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (u j))
    (hw : ∀ j, Nonempty (RadialBoundary.WeakRadialWitness (u j))) :
    ∃ G : Profile N, Integrable G (lebesgue N) ∧
      ∀ᶠ j in atTop, ∀ᵐ x ∂lebesgue N, |u j x|^p ≤ G x ∧ |u j x|^2 ≤ G x := by
  obtain ⟨b,hpb,C,hC,hbound⟩ := ground_power_envelope hn ha han hp hp2 hq hg hw
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp0 : 0<p := by linarith [div_pos ha hn0]
  have hb : 0<b := pos_of_mul_pos_right (hn0.trans hpb) hp0.le
  let L := max ((2:ℝ)^p) 4
  let D := max (C^p) (C^2)
  let I := (Metric.ball (0:Space N) 1).indicator (fun _ : Space N => L)
  let G := fun x : Space N => I x+D*outerWeight (p*b) x
  have hI : Integrable I (lebesgue N) := by
    change Integrable I volume
    exact (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  refine ⟨G,hI.add ((outer_weight_integrable hn hpb).const_mul D),?_⟩
  have hD : 0 ≤ D := (sq_nonneg _).trans (le_max_right _ _)
  filter_upwards [hbound,eventual_cap hn ha han hp hp2 hq hg 1 zero_lt_one] with j hbnd hcap
  filter_upwards [hbnd,hcap,(hg j).isSolution.2.1] with x htail hsmall hnn
  have hx2 : u j x ≤ 2 := by linarith
  rw [abs_of_nonneg hnn]
  by_cases hx : x ∈ Metric.ball (0:Space N) 1
  · have hix : I x=L := indicator_of_mem hx _
    have hg' : L ≤ G x := by
      dsimp only [G]; rw [hix]; exact le_add_of_nonneg_right (mul_nonneg hD (outer_nonneg _ _))
    exact ⟨(Real.rpow_le_rpow hnn hx2 hp0.le).trans ((le_max_left _ _).trans hg'),
      (by have := sq_nonneg (2-u j x); nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (by linarith : 0 ≤ 2+u j x),
        (le_max_right ((2:ℝ)^p) 4 : 4≤L)])⟩
  · have hr : 1≤‖x‖ := by simpa using hx
    have hr0 : 0<‖x‖ := by linarith
    have hu := htail (norm_pos_iff.mp hr0)
    have eqn : G x = D*‖x‖^(-(p*b)) := by
      dsimp only [G,I,outerWeight]; rw [indicator_of_notMem hx,indicator_of_mem (show ‖x‖ ∈ Ici (1:ℝ) from hr),zero_add]
    rw [eqn]
    have hh (s : ℝ) (hs : 0 < s) (hps : p ≤ s) (hCs : C^s≤D) :
        (u j x)^s ≤ D*‖x‖^(-(p*b)) := by
      have hv := Real.rpow_le_rpow hnn hu hs.le
      rw [Real.mul_rpow hC (Real.rpow_nonneg (norm_nonneg _) _),←Real.rpow_mul (norm_nonneg _)] at hv
      exact hv.trans (mul_le_mul hCs (Real.rpow_le_rpow_of_exponent_le hr (by nlinarith [mul_nonneg (sub_nonneg.mpr hps) hb.le]))
        (Real.rpow_nonneg (norm_nonneg _) _) hD)
    have hCs : C^(2:ℝ) ≤ D := by simpa only [Real.rpow_two] using (le_max_right (C^p) (C^2))
    exact ⟨hh p hp0 le_rfl (le_max_left _ _),by simpa only [Real.rpow_two] using (hh 2 two_pos hp2.le hCs)⟩
end HardCap
end

-- Conjectures.Tfc.Tf024.LimitMoments
section
open TfcTf000 MeasureTheory Filter Set RadialBoundary
open scoped Topology
namespace HardCap
set_option maxHeartbeats 700000 in
theorem limit_moments {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j))
    (hw : ∀ j, Nonempty (WeakRadialWitness (v j))) (hm : ∀ j, Continuous (v j))
    {u : Profile N} (hv : ∀ᵐ x ∂lebesgue N, Tendsto (fun j => v j x) atTop (𝓝 (u x))) :
    let H := (N:ℝ)*(p-1)-α
    Tendsto (fun j => massL2 (v j)) atTop (𝓝 (massL2 u)) ∧
    Tendsto (fun j => localLq (q j) (v j)) atTop (𝓝 (H/((N:ℝ)+α)*massL2 u)) ∧
    Tendsto (fun j => interaction ⟨N,α,p,q j⟩ (v j)) atTop (𝓝 ((N:ℝ)*p/((N:ℝ)+α)*massL2 u)) := by
  intro H
  obtain ⟨G,hG,hb⟩ := integrable_envelope hn ha han hp hp2 hq hg hw
  have hA : Tendsto (fun j => massL2 (v j)) atTop (𝓝 (massL2 u)) := by
    unfold massL2
    apply tendsto_integral_filter_of_dominated_convergence G
    · exact Eventually.of_forall fun j => ((hm j).abs.pow 2).aestronglyMeasurable
    · exact hb.mono fun j hj => hj.mono fun x hx => by
        simpa only [Real.norm_of_nonneg (sq_nonneg |v j x|)] using hx.2
    · exact hG
    · exact hv.mono fun x hx => hx.abs.pow 2
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp1 : 1<p := by linarith [div_pos ha hn0]
  have hq1 j : 1<q j := hp1.trans (hg j).isAdmissible.q_gt_p
  have hs := add_pos hn0 ha
  have hB := balance_limit (A:=fun j => massL2 (v j)) (B:=fun j => localLq (q j) (v j)) (p:=p) hs hq hA (fun j => ground_moment_ratio (a:=⟨N,α,p,q j⟩) (u:=v j) (hg j) hp1 (hq1 j))
  refine ⟨hA,hB,?_⟩
  have he : massL2 u+((N:ℝ)*(p-1)-α)/((N:ℝ)+α)*massL2 u=(N:ℝ)*p/((N:ℝ)+α)*massL2 u := by
    field_simp [hs.ne']; ring
  rw [←he]
  exact (hA.add hB).congr' (Eventually.of_forall fun j => (ground_moment_eq (a:=⟨N,α,p,q j⟩) (u:=v j) (hg j) hp1 (hq1 j)).symm)
end HardCap
end

-- Conjectures.Tfc.Tf024.ContinuousKernel
section
open MeasureTheory TfcTf000
open scoped ENNReal Topology
namespace HardCap
theorem continuous_kernel_row {N : ℕ} {s t : ℝ≥0∞} [Fact (1 ≤ s)] [Fact (1 ≤ t)]
    [ENNReal.HolderConjugate s t] (hs : s≠∞) {K f : Profile N}
    (hK : MemLp K s volume) (hf : MemLp f t volume) :
    Continuous (fun x : Space N => ∫ y, K (x-y)*f y) := by
  let g (x : Space N) : C(Space N,Space N) := ⟨fun y => x-y,continuous_const.sub continuous_id⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g (continuous_fst.sub continuous_snd)
  have hmp (x : Space N) : MeasurePreserving (g x) volume volume := Measure.measurePreserving_sub_left _ _
  let k (x : Space N) := Lp.compMeasurePreserving (g x) (hmp x) (hK.toLp K)
  have hk : Continuous k := continuous_const.compMeasurePreservingLp hg hmp hs
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure (Space N)) s t
  have hc : Continuous (fun x => P (k x) (hf.toLp f)) := (P.flip (hf.toLp f)).continuous.comp hk
  apply hc.congr
  intro x
  change (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ _ _ _ _ = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  have hrow := (hmp x).quasiMeasurePreserving.ae hK.coeFn_toLp
  filter_upwards [Lp.coeFn_compMeasurePreserving (hK.toLp K) (hmp x),hrow,hf.coeFn_toLp] with y h1 h2 h3
  change (k x y)*(hf.toLp f y)=_
  change k x y = hK.toLp K (x-y) at h1
  change hK.toLp K (x-y)=K (x-y) at h2
  rw [h1,h2,h3]
end HardCap
end

-- Conjectures.Tfc.Tf024.AllPowers
section
open TfcTf000 MeasureTheory
open scoped ENNReal
namespace HardCap
theorem all_powers {a : Parameters} {u : Profile a.N} (hu : IsGroundState a u)
    {s : ℝ} (hs : 2 ≤ s) : Integrable (absPow s u) (lebesgue a.N) := by
  let M := lpNorm u ∞ (lebesgue a.N)
  have hm := ae_le_lpNorm_exponent_top (hu.isSolution.memLp_top hu.isAdmissible)
  have h2 := hu.isSolution.1.1.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  apply (h2.const_mul (M^(s-2))).mono'
    ((hu.isSolution.1.1.aestronglyMeasurable.aemeasurable.abs.pow_const s).aestronglyMeasurable)
  filter_upwards [hm] with x hx
  change ‖(|u x|^s)‖ ≤ M^(s-2)*‖u x‖^2
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hv : |u x| ≤ M := by simpa [Real.norm_eq_abs] using hx
  rcases eq_or_lt_of_le (abs_nonneg (u x)) with hz|hz
  · rw [←hz,Real.zero_rpow (by linarith : s≠0)]; simp
  have hh := Real.rpow_le_rpow (abs_nonneg _) hv (by linarith : 0≤ s-2)
  calc
    _ = |u x|^(s-2)*|u x|^2 := by
      rw [← Real.rpow_two,← Real.rpow_add hz]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
end HardCap
end

-- Conjectures.Tfc.Tf024.ContinuousField
section
namespace HardCap
open TfcTf000 MeasureTheory SolutionRegularity
theorem continuous_row_real {N : ℕ} {K f : Profile N} {t r : ℝ}
    (ht : 1<t) (hr : 1<r) (h : 1/t+1/r=1)
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) (hf : MemLp f (ENNReal.ofReal r) (lebesgue N)) :
    Continuous (kernelPotential K f) := by
  have ht0 := zero_lt_one.trans ht
  have hr0 := zero_lt_one.trans hr
  haveI : Fact (1≤ENNReal.ofReal t) := ⟨by simpa using ENNReal.ofReal_le_ofReal ht.le⟩
  haveI : Fact (1≤ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr.le⟩
  haveI : ENNReal.HolderConjugate (ENNReal.ofReal t) (ENNReal.ofReal r) := by
    apply ENNReal.holderConjugate_iff.mpr
    rw [← ENNReal.ofReal_inv_of_pos ht0,← ENNReal.ofReal_inv_of_pos hr0,← ENNReal.ofReal_add (inv_nonneg.mpr ht0.le) (inv_nonneg.mpr hr0.le)]
    simpa [one_div] using congrArg ENNReal.ofReal h
  exact continuous_kernel_row ENNReal.ofReal_ne_top hK hf
theorem ground_continuous_potential {a : Parameters} {u : Profile a.N} (h : IsGroundState a u)
    (hp : a.p<2) : Continuous (potential a u) := by
  have ha := h.isAdmissible
  have hn := ha.N_pos_real
  have hratio : 1+a.alpha/a.N<a.p := by
    simpa only [add_div,div_self hn.ne'] using ha.2.2.2.1
  obtain ⟨r,s,t,v,hr,hs,ht,hv,h1,h2,hnear,hfar,hlo,slo⟩ :=
    fixed_kernel_exponents hn ha.alpha_pos ha.alpha_lt_N hratio hp
  have kr := rieszNearKernel_memLp ha.1 ha.alpha_pos ha.alpha_lt_N (zero_lt_one.trans ht) hnear
  have ks := rieszFarKernel_memLp ha.1 ha.alpha_pos ha.alpha_lt_N (zero_lt_one.trans hv) hfar
  have dr := absPow_memLp h.isSolution.1.1.aestronglyMeasurable (zero_lt_one.trans hr) (all_powers h hlo)
  have ds := absPow_memLp h.isSolution.1.1.aestronglyMeasurable (zero_lt_one.trans hs) (all_powers h slo)
  have hc := (continuous_row_real ht hr h1 kr dr).add (continuous_row_real hv hs h2 ks ds)
  obtain ⟨_,_,br⟩ := convolution_rows_bounded ht hr h1 kr dr
  obtain ⟨_,_,bs⟩ := convolution_rows_bounded hv hs h2 ks ds
  exact hc.congr fun x => (potential_eq_split (br x).1 (bs x).1).symm
end HardCap
end

-- Conjectures.Tfc.Tf024.PatchScaling
section
namespace HardCap
open TfcTf000 MeasureTheory OuterShell SmallSetInteraction
theorem patch_scaling {N : ℕ} (a t : ℝ) (S : Set (Space N)) :
    densitySelfInteraction N a (constantPatch N t S) =
    t^2*densitySelfInteraction N a (constantPatch N 1 S) := by
  have eqn (x : Space N) : constantPatch N t S x=t*constantPatch N 1 S x := by
    by_cases hx : x∈S <;> simp [constantPatch,hx]
  have eqV (x : Space N) : densityPotential N a (constantPatch N t S) x =
      t*densityPotential N a (constantPatch N 1 S) x := by
    unfold densityPotential
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [eqn y]; ring
  unfold densitySelfInteraction
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [eqV,eqn]; ring
end HardCap
end

-- Conjectures.Tfc.Tf024.InsertionLimits
section
open Filter
open scoped Topology
namespace HardCap
theorem small_positive_power {a : ℝ} (ha : 0<a) :
    Tendsto (fun t : ℝ => t^a) (𝓝[>] 0) (𝓝 0) := by
  have hh := (Real.continuousAt_rpow_const (0:ℝ) a (Or.inr ha.le)).tendsto
  simpa [Real.zero_rpow ha.ne'] using hh.mono_left (nhdsWithin_le_nhds)
theorem insertion_cost_limit {p q A : ℝ} (hp : p<2) (hq : p<q) :
    Tendsto (fun t : ℝ => A*(t^2/2+t^q/q)/t^p) (𝓝[>] 0) (𝓝 0) := by
  have hh := ((small_positive_power (sub_pos.mpr hp)).div_const 2).add
    ((small_positive_power (sub_pos.mpr hq)).div_const q)
  apply (show Tendsto (fun t : ℝ => A*(t^((2:ℝ)-p)/2+t^(q-p)/q)) _ (𝓝 0) by
    simpa using hh.const_mul A).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
  rw [Real.rpow_sub ht,Real.rpow_sub ht,Real.rpow_two]
  ring
theorem insertion_interaction_limit {p I D : ℝ} (hp : 0<p) :
    Tendsto (fun t : ℝ => (2*t^p*I+(t^p)^2*D)/t^p) (𝓝[>] 0) (𝓝 (2*I)) := by
  have hh := (small_positive_power hp).mul_const D
  apply (show Tendsto (fun t : ℝ => 2*I+t^p*D) _ (𝓝 (2*I)) by
    simpa using hh.const_add (2*I)).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
  field_simp [(Real.rpow_pos_of_pos ht p).ne']
end HardCap
end

-- Conjectures.Tfc.Tf024.ZeroSet
section
namespace HardCap
open TfcTf000 MeasureTheory Filter OuterShell SmallSetInteraction
open scoped Topology ENNReal
theorem zero_patch_integral {a : Parameters} {u : Profile a.N} (h : IsGroundState a u) (hp : a.p<2)
    {S : Set (Space a.N)} (hS : MeasurableSet S) (hfin : lebesgue a.N S ≠ ∞)
    (hz : ∀ᵐ x ∂lebesgue a.N, x∈S → u x=0) : (∫ x in S, potential a u x ∂lebesgue a.N) ≤ 0 := by
  have sol := h.isSolution
  have data (t : ℝ) (ht : 0<t) := insert_data sol.1 h.isAdmissible sol.2.1 sol.2.2.1 ht hS hfin hz
  let w := fun t : ℝ => insert u t S
  let I := ∫ x in S, potential a u x ∂lebesgue a.N
  let D := densitySelfInteraction a.N a.alpha (constantPatch a.N 1 S)
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), AdmissibleFunction a (w t) ∧ NonzeroAE (w t) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
    exact ⟨(data t ht).1,(data t ht).2.2.1⟩
  have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t^a.p := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t) using Real.rpow_pos_of_pos ht _
  have hc := (insertion_cost_limit (A := (lebesgue a.N).real S) hp h.isAdmissible.q_gt_p).congr'
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), _ = (localEnergy a (w t)-localEnergy a u)/t^a.p from by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
      rw [(data t ht).2.2.2.1])
  have hd := (insertion_interaction_limit (I := I) (D := D) h.isAdmissible.p_pos).congr'
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), _ = (interaction a (w t)-interaction a u)/t^a.p from by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
      rw [(data t ht).2.2.2.2,patch_scaling])
  have H := h.normalized_first_variation_nonnegative hw hm (small_positive_power h.isAdmissible.p_pos) hc hd
  have hh : 2*I/(2*a.p) ≤ 0 := by linarith
  exact le_of_not_gt fun hI => (not_lt_of_ge hh) (div_pos (mul_pos two_pos hI) (mul_pos two_pos h.isAdmissible.p_pos))
end HardCap
end

-- Conjectures.Tfc.Tf024.GroundPositive
section
open TfcTf000 MeasureTheory SolutionRegularity
open scoped ENNReal
namespace HardCap
theorem ground_positive {a : Parameters} {u : Profile a.N} (h : IsGroundState a u) (hp : a.p<2) :
    ∀ᵐ x ∂lebesgue a.N, 0<u x := by
  let μ := lebesgue a.N
  letI : SigmaFinite μ := by dsimp [μ,lebesgue]; infer_instance
  have sol := h.isSolution
  have hm := sol.1.1.aestronglyMeasurable
  let f := hm.mk u
  have hmeas : Measurable f := hm.stronglyMeasurable_mk.measurable
  let Z := {x | f x = 0}
  have hZ : MeasurableSet Z := measurableSet_eq_fun hmeas measurable_const
  have nullZ : μ Z = 0 := by
    by_contra hn
    obtain ⟨S,hS,sub,hpos,hfin⟩ := Measure.exists_subset_measure_lt_top hZ (pos_iff_ne_zero.mpr hn)
    have zero : ∀ᵐ x ∂μ, x∈S → u x=0 := by
      filter_upwards [hm.ae_eq_mk] with x hx hxs
      exact hx.trans (sub hxs)
    have hj := zero_patch_integral h hp hS hfin.ne zero
    obtain ⟨s,hs,hi⟩ := exists_supercritical_power h.isAdmissible sol
    obtain ⟨C,_,bound⟩ := potential_bounded_of_supercritical_power h.isAdmissible sol.1 hs hi
    have hmV : AEStronglyMeasurable (potential a u) μ :=
      kernelPotential_meas (rieszKernel_measurable a.N a.alpha).aestronglyMeasurable
        (hm.aemeasurable.abs.pow_const a.p).aestronglyMeasurable
    have hiV : IntegrableOn (potential a u) S μ :=
      Measure.integrableOn_of_bounded hfin.ne hmV (ae_of_all _ (fun x => by
        simpa only [Real.norm_eq_abs] using (bound x).2))
    have hsup : Function.support (potential a u)=Set.univ :=
      Set.eq_univ_of_forall fun x => (field_pos h x).ne'
    have hstrict : 0<∫ x in S, potential a u x ∂μ := by
      apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (field_pos h x).le) hiV).2
      simpa only [hsup,Measure.restrict_apply_univ] using hpos
    exact hstrict.not_ge hj
  have haway : ∀ᵐ x ∂μ, x∉Z := by simpa only [ae_iff,not_not,Set.setOf_mem_eq] using nullZ
  filter_upwards [haway,hm.ae_eq_mk,sol.2.1] with x hx he hnn
  exact lt_of_le_of_ne hnn (fun hz => hx (he.symm.trans hz.symm))
end HardCap
end

-- Conjectures.Tfc.Tf024.Response
section
open scoped NNReal
namespace HardCap
noncomputable def responseMap (a b : ℝ) : ℝ≥0 → ℝ≥0 := fun x => x^a+x^b
theorem response_strict {a b : ℝ} (ha : 0<a) (hb : 0<b) : StrictMono (responseMap a b) := by
  intro x y h
  exact add_lt_add (NNReal.rpow_lt_rpow h ha) (NNReal.rpow_lt_rpow h hb)
theorem response_onto {a b : ℝ} (ha : 0<a) (hb : 0<b) : Function.Surjective (responseMap a b) := by
  intro y
  let z := y^(a⁻¹)
  have hz : z^a = y := by rw [← NNReal.rpow_mul,inv_mul_cancel₀ ha.ne',NNReal.rpow_one]
  have hc : Continuous (responseMap a b) :=
    (NNReal.continuous_rpow_const ha.le).add (NNReal.continuous_rpow_const hb.le)
  have hlo : responseMap a b 0 ≤ y := by simp [responseMap, NNReal.zero_rpow ha.ne',NNReal.zero_rpow hb.ne']
  have hhi : y ≤ responseMap a b z := by unfold responseMap; rw [hz]; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by positivity : 0≤z) hc.continuousOn ⟨hlo,hhi⟩
  exact ⟨x,hx⟩
noncomputable def responseIso {a b : ℝ} (ha : 0<a) (hb : 0<b) : ℝ≥0 ≃o ℝ≥0 :=
  (response_strict ha hb).orderIsoOfSurjective _ (response_onto ha hb)
end HardCap
end

-- Conjectures.Tfc.Tf024.ContinuousGround
section
open TfcTf000 MeasureTheory Filter
namespace HardCap
theorem continuous_ground {a : Parameters} {u : Profile a.N} (h : IsGroundState a u) (hp : a.p<2) :
    ∃ v : Profile a.N, Continuous v ∧ u =ᵐ[lebesgue a.N] v ∧ ∀ x, 0<v x := by
  let iso := responseIso (sub_pos.mpr hp) (sub_pos.mpr h.isAdmissible.q_gt_p)
  let V (x : Space a.N) : NNReal := ⟨potential a u x,(field_pos h x).le⟩
  have hc : Continuous V := (ground_continuous_potential h hp).subtype_mk _
  let v (x : Space a.N) : ℝ := (iso.symm (V x) : NNReal)
  refine ⟨v,continuous_subtype_val.comp (iso.symm.continuous.comp hc),?_,?_⟩
  · filter_upwards [ground_positive h hp,h.isSolution.2.2.2] with x hx he
    let z : NNReal := ⟨u x,hx.le⟩
    have eqn : iso z = V x := by
      apply Subtype.ext
      exact (RadialBoundary.boundaryNonlinearity_of_equation hx he).symm
    have hh := congrArg (fun t : NNReal => (t:ℝ)) (iso.symm_apply_apply z)
    rw [eqn] at hh
    exact hh.symm
  · intro x
    change 0 < ((iso.symm (V x) : NNReal) : ℝ)
    have hzero : iso 0=0 := by
      change (0:NNReal)^(2-a.p)+0^(a.q-a.p)=0
      rw [NNReal.zero_rpow (sub_pos.mpr hp).ne',NNReal.zero_rpow (sub_pos.mpr h.isAdmissible.q_gt_p).ne',add_zero]
    have hpos : iso 0<V x := by rw [hzero]; exact field_pos h x
    exact (show (0:NNReal) < iso.symm (V x) from ((iso.lt_symm_apply)).2 hpos)
end HardCap
end

-- Conjectures.Tfc.Tf024.ScalarLimit
section
open Filter Set
open scoped Topology
namespace HardCap
theorem scalar_limit {a z V : ℝ} {v q : ℕ → ℝ} (ha : 0<a) (hz : 0≤z) (hz1 : z≤1)
    (hv : Tendsto v atTop (𝓝 z)) (hn : ∀ j, 0≤v j) (hq : Tendsto q atTop atTop)
    (hV : Tendsto (fun j => (v j)^a+(v j)^(q j)) atTop (𝓝 V)) :
    z=min (V^(1/a)) 1 := by
  have hbase := hv.rpow_const (Or.inr ha.le)
  have hle : z^a≤V := le_of_tendsto_of_tendsto' hbase hV
    (fun j => le_add_of_nonneg_right (Real.rpow_nonneg (hn j) _))
  rcases hz1.lt_or_eq with hlt | heq
  · let b := (z+1)/2
    have hzb : z<b := by dsimp [b]; linarith
    have hb : b<1 := by dsimp [b]; linarith
    have hpow := (tendsto_rpow_atTop_of_base_lt_one b (by linarith : -1<b) hb).comp hq
    have hzero : Tendsto (fun j => (v j)^(q j)) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun j => Real.rpow_nonneg (hn j) _) _ hpow
      filter_upwards [hv.eventually_lt_const hzb,hq.eventually_ge_atTop 0] with j hj hqj
      exact Real.rpow_le_rpow (hn j) hj.le hqj
    have he : V=z^a := tendsto_nhds_unique hV (by simpa using hbase.add hzero)
    rw [he,←Real.rpow_mul hz,mul_one_div_cancel ha.ne',Real.rpow_one,min_eq_left hz1]
  · subst z
    rw [Real.one_rpow] at hle
    exact (min_eq_right (Real.one_le_rpow hle (one_div_nonneg.mpr ha.le))).symm
end HardCap
end

-- Conjectures.Tfc.Tf024.UniformResponse
section
open Filter Set
open scoped Topology
namespace HardCap
theorem uniform_response {X : Type*} {v V : ℕ → X → ℝ} {a C : ℝ} {q : ℕ → ℝ}
    (ha : 0<a) (hq : Tendsto q atTop atTop) (hn : ∀ j x, 0≤v j x)
    (he : ∀ j x, V j x=(v j x)^a+(v j x)^(q j))
    (hb : ∀ᶠ j in atTop, ∀ x, V j x≤C)
    (hc : ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop, ∀ x, v j x≤1+ε) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop, ∀ x, |v j x-min ((V j x)^(1/a)) 1|<ε := by
  intro ε hε
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose k hk x hx using h
  have hkt : Tendsto k atTop atTop := tendsto_atTop.2 fun n =>
    (eventually_ge_atTop n).mono fun j hj => hj.trans (hk j)
  let t := fun j => v (k j) (x j)
  let w := fun j => V (k j) (x j)
  have ht : ∀ᶠ j in atTop, t j ∈ Icc 0 2 := by
    filter_upwards [hkt.eventually (hc 1 zero_lt_one)] with j hj
    exact ⟨hn _ _,by simpa only [one_add_one_eq_two] using hj (x j)⟩
  have hw : ∀ᶠ j in atTop, w j ∈ Icc 0 C := by
    filter_upwards [hkt.eventually hb] with j hj
    refine ⟨?_,hj _⟩
    dsimp [w]; rw [he]; exact add_nonneg (Real.rpow_nonneg (hn _ _) _) (Real.rpow_nonneg (hn _ _) _)
  obtain ⟨z,hz,s,hs,hsl⟩ := isCompact_Icc.tendsto_subseq' ht.frequently
  obtain ⟨W,_,r,hr,hrl⟩ := isCompact_Icc.tendsto_subseq' (hs.tendsto_atTop.eventually hw).frequently
  let m := s ∘ r
  have hmt : Tendsto m atTop atTop := hs.tendsto_atTop.comp hr.tendsto_atTop
  have hvlim : Tendsto (fun j => t (m j)) atTop (𝓝 z) := hsl.comp hr.tendsto_atTop
  have hwlim : Tendsto (fun j => w (m j)) atTop (𝓝 W) := hrl
  have hz1 : z≤1 := by
    by_contra! hgt
    have hh := (hkt.comp hmt).eventually (hc ((z-1)/2) (by linarith))
    have hle := le_of_tendsto hvlim (hh.mono fun j hj => hj (x (m j)))
    linarith
  have hlaw := scalar_limit ha hz.1 hz1 hvlim (fun j => hn _ _) (hq.comp (hkt.comp hmt))
    (by simpa only [w,t,he,Function.comp_apply] using hwlim)
  have hcl := (hwlim.rpow_const (Or.inr (one_div_pos.mpr ha).le)).min (tendsto_const_nhds (x:=1))
  have hab : Tendsto (fun j => |t (m j)-min ((w (m j))^(1/a)) 1|) atTop (𝓝 0) := by
    simpa only [←hlaw,sub_self,abs_zero] using (hvlim.sub hcl).abs
  exact (not_lt_of_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds hab (fun j => hx (m j)))) hε
end HardCap
end

-- Conjectures.Tfc.Tf024.GroundResponse
section
open TfcTf000 MeasureTheory Filter
open scoped Topology
namespace HardCap
theorem continuous_ground_law {a : Parameters} {v : Profile a.N} (h : IsGroundState a v) (hp : a.p<2)
    (hc : Continuous v) (hn : ∀ x, 0<v x) (x : Space a.N) :
    potential a v x=(v x)^(2-a.p)+(v x)^(a.q-a.p) := by
  have eqn : potential a v =ᵐ[(volume : Measure (Space a.N))] fun y => (v y)^(2-a.p)+(v y)^(a.q-a.p) :=
    h.isSolution.2.2.2.mono fun y he => RadialBoundary.boundaryNonlinearity_of_equation (hn y) he
  exact congrFun (Measure.eq_of_ae_eq eqn (ground_continuous_potential h hp)
    ((hc.rpow_const fun y => Or.inl (hn y).ne').add (hc.rpow_const fun y => Or.inl (hn y).ne'))) x
theorem continuous_ground_response {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j))
    (hc : ∀ j, Continuous (v j)) (hpos : ∀ j x, 0<v j x) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop, ∀ x, |v j x-min ((potential ⟨N,α,p,q j⟩ (v j) x)^(1/(2-p))) 1|<ε := by
  obtain ⟨Q,C,hb⟩ := field_uniform hn ha han hp hp2
  apply uniform_response (C:=C) (q:=fun j => q j-p) (sub_pos.mpr hp2)
  · exact tendsto_atTop.2 fun n => (hq.eventually_ge_atTop (n+p)).mono fun j hj => by linarith
  · exact fun j x => (hpos j x).le
  · exact fun j => continuous_ground_law (a:=⟨N,α,p,q j⟩) (hg j) hp2 (hc j) (hpos j)
  · filter_upwards [hq.eventually_ge_atTop Q] with j hj x
    exact (le_abs_self _).trans (hb _ hj _ (hg j) x)
  · intro ε hε
    filter_upwards [eventual_cap hn ha han hp hp2 hq hg ε hε] with j hj x
    have eqn := Measure.eq_of_ae_eq (μ := (volume : Measure (Space N)))
      (hj.mono fun y hy => max_eq_right hy) ((hc j).max (continuous_const (y:=1+ε))) continuous_const
    exact max_eq_right_iff.mp (congrFun eqn x)
end HardCap
end

-- Conjectures.Tfc.Tf024.UniformComposition
section
open Filter Set
open scoped Topology
namespace HardCap
theorem uniform_compact_comp {X : Type*} {v : ℕ → X → ℝ} {u : X → ℝ} {A B : ℝ}
    (hv : TendstoUniformly v u atTop) (hb : ∀ᶠ j in atTop, ∀ x, v j x ∈ Icc A B)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc A B)) :
    TendstoUniformly (fun j x => f (v j x)) (fun x => f (u x)) atTop := by
  have hu x : u x ∈ Icc A B := isClosed_Icc.mem_of_tendsto (hv.tendsto_at x) (hb.mono fun j hj => hj x)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 hv δ hδ,hb] with j hj hb' x
  exact hd _ (hu x) _ (hb' x) (hj x)
end HardCap
end

-- Conjectures.Tfc.Tf024.ProfileUniform
section
open TfcTf000 MeasureTheory Filter Set
open scoped Topology
namespace HardCap
theorem profile_uniform {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j))
    (hc : ∀ j, Continuous (v j)) (hpos : ∀ j x, 0<v j x) {V : Profile N}
    (hV : TendstoUniformly (fun j => potential ⟨N,α,p,q j⟩ (v j)) V atTop) :
    let u := fun x => min ((V x)^(1/(2-p))) 1
    Continuous V ∧ Continuous u ∧ TendstoUniformly v u atTop ∧
    TendstoUniformly (fun j x => (v j x)^p) (fun x => (u x)^p) atTop := by
  intro u
  let R := fun t : ℝ => min (t^(1/(2-p))) 1
  have hR : Continuous R := (Real.continuous_rpow_const (one_div_pos.mpr (sub_pos.mpr hp2)).le).min continuous_const
  obtain ⟨Q,C,hb⟩ := field_uniform hn ha han hp hp2
  have hnear := continuous_ground_response hn ha han hp hp2 hq hg hc hpos
  have hcv := hV.continuous (Frequently.of_forall fun j => ground_continuous_potential (hg j) hp2)
  have hRlim := uniform_compact_comp (A:=0) (B:=C) hV (by
    filter_upwards [hq.eventually_ge_atTop Q] with j hj x
    exact ⟨(field_pos (hg j) x).le,(le_abs_self _).trans (hb _ hj _ (hg j) x)⟩) hR.continuousOn
  have hul : TendstoUniformly v u atTop := by
    apply Metric.tendstoUniformly_iff.2
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 hRlim (ε/2) (half_pos hε),hnear (ε/2) (half_pos hε)] with j hj hk x
    apply (dist_triangle _ (R (potential ⟨N,α,p,q j⟩ (v j) x)) _).trans_lt
    have h1 := hj x
    have h2 : dist (R (potential ⟨N,α,p,q j⟩ (v j) x)) (v j x)<ε/2 := by
      rw [dist_comm,Real.dist_eq]; exact hk x
    exact (add_lt_add h1 h2).trans_le (by linarith)
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp0 : 0<p := by linarith [div_pos ha hn0]
  refine ⟨hcv,hR.comp hcv,hul,?_⟩
  apply uniform_compact_comp (A:=0) (B:=2) hul _ (Real.continuous_rpow_const hp0.le).continuousOn
  filter_upwards [Metric.tendstoUniformly_iff.1 hul 1 zero_lt_one] with j hj x
  refine ⟨(hpos _ _).le,?_⟩
  have H := hj x
  rw [Real.dist_eq,abs_lt] at H
  have H' : u x≤1 := min_le_right _ _
  linarith [H.1]
end HardCap
end

-- Conjectures.Tfc.Tf024.FrozenGround
section
open TfcTf000 MeasureTheory
namespace HardCap
noncomputable def frozenGround := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ground
set_option maxHeartbeats 800000 in
theorem from_frozen {N : ℕ} {α p q : ℝ} (hn : 2≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 1+α/N<p) (hq : 2*N*p/((N:ℝ)+α)<q) {g : Profile N} (h : frozenGround N α p q g) :
    IsGroundState ⟨N,α,p,q⟩ g := by
  let a : Parameters := ⟨N,α,p,q⟩
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have har : a.IsAdmissible := ⟨by dsimp [a]; omega,ha,lt_of_lt_of_le han (min_le_right _ _),
    by change ((N:ℝ)+α)/N<p; simpa [add_div,hn0.ne'] using hp,hq⟩
  obtain ⟨⟨h2,hq',hnz,hP⟩,hnn,he,hmin⟩ := h
  refine ⟨har,⟨⟨h2,hq'⟩,hnn,hnz,he⟩,⟨⟨h2,hq'⟩,hnz,?_⟩,?_⟩
  · rw [pohozaev_eq_localEnergy]; exact hP
  · intro w hw
    apply hmin w
    exact ⟨hw.1.1,hw.1.2,hw.2.1,(pohozaev_eq_localEnergy a w).symm.trans hw.2.2⟩
end HardCap
end

-- Conjectures.Tfc.Tf024.PeakAtOrigin
section
open TfcTf000 TfcTf000.RadialBoundary MeasureTheory Set Filter
open scoped Topology
namespace HardCap
theorem center_profile {N : ℕ} (hN : 1≤N) {v : Profile N} (hv : Continuous v)
    (w : WeakRadialWitness v) :
    (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ v =ᵐ[lebesgue N] fun x => f ‖x‖) ∧
      ∀ᵐ x ∂lebesgue N, v x≤v 0 := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hn : ∀ᵐ x ∂(volume : Measure (Space N)), x ≠ 0 := volume.ae_ne _
  have hrad : ∀ r : ℝ, 0<r → w.radial r ≤ v 0 := by
    intro r hr
    by_contra! gap
    let S := {x : Space N | v x < w.radial r ∧ ‖x‖<r}
    have hS : S ∈ 𝓝 (0:Space N) := (hv.continuousAt.eventually_lt_const gap).and
      (continuous_norm.continuousAt.eventually_lt_const (by simpa using hr : ‖(0:Space N)‖<r))
    have hae : ∀ᵐ x ∂(volume : Measure (Space N)), v x=w.radial ‖x‖ ∧ x≠0 := w.ae_eq.and hn
    obtain ⟨x,hx,he,hne⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (Measure.measure_pos_of_mem_nhds volume hS).ne' (ae_restrict_of_ae hae)
    exact (not_lt_of_ge ((w.antitone (norm_pos_iff.mpr hne) hr hx.2.le).trans he.ge)) hx.1
  let f := fun r : ℝ => if r=0 then v 0 else w.radial r
  have hr : ∀ᵐ x ∂lebesgue N, v x=f ‖x‖ := by
    filter_upwards [w.ae_eq,hn] with x hx hn
    simpa [f,norm_ne_zero_iff.mpr hn] using hx
  refine ⟨⟨f,?_,hr⟩,?_⟩
  · intro r hr s hs hrs
    by_cases h : r=0
    · subst r; by_cases h : s=0
      · simp [h]
      · simpa [f,h] using hrad s (lt_of_le_of_ne hs (Ne.symm h))
    · have hpos := lt_of_le_of_ne hr (Ne.symm h)
      have hspos := lt_of_lt_of_le hpos hrs
      simpa [f,h,hspos.ne'] using w.antitone hpos hspos hrs
  · filter_upwards [w.ae_eq,hn] with x hx hn
    rw [hx]; exact hrad _ (norm_pos_iff.mpr hn)
end HardCap
end

-- Conjectures.Tfc.Tf024.CenteredGround
section
open TfcTf000 RadialBoundary MeasureTheory Set
namespace HardCap
theorem centered_ground {a : Parameters} {g : Profile a.N} (h : IsGroundState a g) (hp : a.p<2) :
    ∃ (z : Space a.N) (v : Profile a.N), (v =ᵐ[lebesgue a.N] fun x => g (x+z)) ∧
      Continuous v ∧ (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ v =ᵐ[lebesgue a.N] fun x => f ‖x‖) ∧
      IsGroundState a v ∧ (∀ x, 0<v x) ∧ (∀ᵐ x ∂lebesgue a.N, v x≤v 0) := by
  obtain ⟨w,hw,⟨z,hz⟩,⟨ww⟩⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness h
  obtain ⟨v,hv,he,pos⟩ := continuous_ground hw hp
  let wv : WeakRadialWitness v := { ww with ae_eq := he.symm.trans ww.ae_eq }
  have hc := center_profile h.isAdmissible.1 hv wv
  have hm : MeasurePreserving (fun x : Space a.N => x+z) (lebesgue a.N) (lebesgue a.N) :=
    measurePreserving_add_right volume z
  refine ⟨z,v,?_,hv,hc.1,(isGroundState_congr_ae he).1 hw,pos,hc.2⟩
  filter_upwards [hm.quasiMeasurePreserving.ae hz,he] with x hx hvx
  change g (x+z)=w (x+z-z) at hx
  simpa using hvx.symm.trans (show w x = g (x+z) by simpa using hx.symm)
end HardCap
end

-- Conjectures.Tfc.Tf024.PeakMoment
section
open MeasureTheory
namespace HardCap
theorem peak_dominates_moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} {q M : ℝ} (hq : 2 < q) (hm : ∀ᵐ x ∂μ, |u x| ≤ M)
    (hA : Integrable (fun x => |u x| ^ (2:ℕ)) μ) (hB : Integrable (fun x => |u x| ^ q) μ) :
    (∫ x, |u x|^q ∂μ) ≤ M^(q-2)*(∫ x, |u x|^2 ∂μ) := by
  rw [← integral_const_mul]
  apply integral_mono_ae hB (hA.const_mul _)
  filter_upwards [hm] with x hx
  calc
    |u x|^q = |u x|^(q-2)*|u x|^(2:ℕ) := by
      rw [← Real.rpow_natCast]
      rcases (abs_nonneg (u x)).eq_or_lt with he|he
      · rw [←he,Real.zero_rpow (by linarith : q ≠ 0),Real.zero_rpow (by linarith : q-2 ≠ 0),zero_mul]
      · rw [← Real.rpow_add he]; congr 1; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hx (by linarith)) (sq_nonneg _)
end HardCap
end

-- Conjectures.Tfc.Tf024.PeakFloor
section
open TfcTf000 MeasureTheory Filter
open scoped Topology
namespace HardCap
theorem eventual_peak_above {N : ℕ} {α p b : ℝ} (hn : 1≤N) (ha : 0<α)
    (hp : 1+α/N<p) (hb0 : 0<b) (hb1 : b<1) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {u : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (u j)) :
    ∀ᶠ j in atTop, ¬ (∀ᵐ x ∂lebesgue N, u j x≤b) := by
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp1 : 1<p := by linarith [div_pos ha hn0]
  let H := (N:ℝ)*(p-1)-α
  have hH : 0<H := by
    have hh := (div_lt_iff₀ hn0).1 (show α/N<p-1 by linarith)
    dsimp [H]; nlinarith
  have hnα : 0<(N:ℝ)+α := by positivity
  have hpow := (tendsto_rpow_atTop_of_base_lt_one b (by linarith) hb1).comp
    (show Tendsto (fun j => q j-2) atTop atTop from tendsto_atTop.2 fun z =>
      (hq.eventually_ge_atTop (z+2)).mono fun j hj => by linarith)
  filter_upwards [hpow.eventually_lt_const (div_pos hH hnα),hq.eventually_gt_atTop 2] with j hj hqj
  intro bound
  have sol := (hg j).isSolution
  have hq0 : 0<q j := by linarith
  have hi := sol.1.2.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
  have hA := sol.1.massL2_pos sol.2.2.1
  have hb := peak_dominates_moment (u := u j) (M := b) hqj (bound.and sol.2.1 |>.mono fun x h => by
      simpa [abs_of_nonneg h.2] using h.1)
    (by simpa only [Real.norm_eq_abs] using sol.1.1.integrable_norm_pow (by norm_num : (2:ℕ)≠0))
    (by simpa [Real.norm_eq_abs,ENNReal.toReal_ofReal hq0.le] using hi)
  change localLq (q j) (u j) ≤ b^(q j-2)*massL2 (u j) at hb
  rw [ground_moment_ratio (hg j) hp1 (by linarith)] at hb
  have hden : 0<(N:ℝ)+α-2*N*p/q j := by
    have h := (div_lt_iff₀ hnα).1 (hg j).1.2.2.2.2
    exact sub_pos.mpr ((div_lt_iff₀ hq0).2 (by linarith))
  have hlow : H/((N:ℝ)+α) ≤ H/((N:ℝ)+α-2*N*p/q j) :=
    div_le_div_of_nonneg_left hH.le hden (sub_le_self _ (by positivity))
  exact (not_lt_of_ge (hlow.trans (le_of_mul_le_mul_right hb hA))) hj
end HardCap
end

-- Conjectures.Tfc.Tf024.PeakConvergence
section
open TfcTf000 MeasureTheory Filter
open scoped Topology
namespace HardCap
theorem centered_peak_converges {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j)) (hc : ∀ j, Continuous (v j))
    (hmax : ∀ j, ∀ᵐ x ∂lebesgue N, v j x≤v j 0) : Tendsto (fun j => v j 0) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    let b := max (1/2:ℝ) ((l+1)/2)
    have hb0 : 0<b := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)
    have hb1 : b<1 := max_lt (by norm_num) (by linarith)
    have hlb : l≤b := le_trans (by linarith : l≤(l+1)/2) (le_max_right _ _)
    filter_upwards [eventual_peak_above hn ha hp hb0 hb1 hq hg] with j hj
    by_contra! hh
    exact hj ((hmax j).mono fun x hx => hx.trans (hh.trans hlb))
  · intro l hl
    let ε := (l-1)/2
    have hε : 0<ε := by dsimp [ε]; linarith
    filter_upwards [eventual_cap hn ha han hp hp2 hq hg ε hε] with j hj
    have he : (fun x => max (v j x) (1+ε)) =ᵐ[(volume : Measure (Space N))] fun _ => 1+ε :=
      hj.mono fun x hx => max_eq_right hx
    have eqn := Measure.eq_of_ae_eq he ((hc j).max continuous_const) continuous_const
    have hh : v j 0 ≤ 1+ε := max_eq_right_iff.mp (congrFun eqn 0)
    dsimp [ε] at hh; linarith
end HardCap
end

-- Conjectures.Tfc.Tf024.FrozenPeak
section
open TfcTf000 MeasureTheory Filter Set
open scoped Topology
namespace HardCap
theorem frozen_center_peak {N : ℕ} {α p : ℝ} (hN : 2 ≤ N) (ha : 0 < α) (han : α < min 2 (N:ℝ))
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} {g : ℕ → Profile N} (hq : Tendsto q atTop atTop)
    (hg : ∀ j, 2*N*p/((N:ℝ)+α)<q j ∧ frozenGround N α p (q j) (g j)) :
    ∃ (z : ℕ → Space N) (v : ℕ → Profile N), (∀ j, (v j =ᵐ[lebesgue N] fun x => g j (x+z j)) ∧
      Continuous (v j) ∧ (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ v j =ᵐ[lebesgue N] fun x => f ‖x‖)) ∧
      Tendsto (fun j => v j 0) atTop (𝓝 1) ∧
      (∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j)) ∧ (∀ j x, 0<v j x) := by
  choose z v shift hc rad ground pos peak using fun j =>
    centered_ground (from_frozen hN ha han hp (hg j).1 (hg j).2) hp2
  exact ⟨z,v,fun j => ⟨shift j,hc j,rad j⟩,
    centered_peak_converges (by omega) ha (lt_of_lt_of_le han (min_le_right _ _)) hp hp2 hq ground hc peak,
    ground,pos⟩
end HardCap
end

-- Conjectures.Tfc.Tf024.DominatedPowers
section
open MeasureTheory Filter
open scoped Topology
namespace HardCap
theorem bound_limit_powers {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ} (hp : 0 < p)
    {v : ℕ → X → ℝ} {u G : X → ℝ} (hv : ∀ᵐ x ∂μ, Tendsto (fun j => v j x) atTop (𝓝 (u x)))
    (hb : ∀ᶠ j in atTop, ∀ᵐ x ∂μ, |v j x|^p ≤ G x ∧ |v j x|^2 ≤ G x) :
    ∀ᵐ x ∂μ, |u x|^p ≤ G x ∧ |u x|^2 ≤ G x := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hb
  have hh : ∀ᵐ x ∂μ, ∀ j, J≤j → |v j x|^p ≤ G x ∧ |v j x|^2 ≤ G x := by
    apply ae_all_iff.2
    intro j
    by_cases h : J≤j
    · exact (hJ j h).mono fun _ h' _ => h'
    · exact ae_of_all _ fun _ hh => (h hh).elim
  filter_upwards [hh,hv] with x hx hlim
  exact ⟨le_of_tendsto (hlim.abs.rpow_const (Or.inr hp.le)) ((eventually_ge_atTop J).mono fun j hj => (hx j hj).1),
    le_of_tendsto (hlim.abs.pow 2) ((eventually_ge_atTop J).mono fun j hj => (hx j hj).2)⟩
theorem integral_power_differences {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ} (hp : 0 < p)
    {v : ℕ → X → ℝ} {u G : X → ℝ} (hG : Integrable G μ) (hm : ∀ j, AEStronglyMeasurable (v j) μ)
    (hv : ∀ᵐ x ∂μ, Tendsto (fun j => v j x) atTop (𝓝 (u x)))
    (hb : ∀ᶠ j in atTop, ∀ᵐ x ∂μ, |v j x|^p ≤ G x ∧ |v j x|^2 ≤ G x) :
    Tendsto (fun j => ∫ x, |v j x-u x|^2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ x, |(|v j x|^p)-(|u x|^p)| ∂μ) atTop (𝓝 0) := by
  have hu := aestronglyMeasurable_of_tendsto_ae atTop hm hv
  have hbu := bound_limit_powers hp hv hb
  constructor
  · have H := tendsto_integral_filter_of_dominated_convergence (fun x => 4*G x)
      (Eventually.of_forall (fun j => ((((hm j).sub hu).aemeasurable.abs.pow_const (2:ℕ)).aestronglyMeasurable)))
      (by
        filter_upwards [hb] with j hj
        filter_upwards [hj,hbu] with x h1 h2
        change ‖|v j x-u x|^2‖ ≤ 4*G x
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg |v j x-u x|), sq_abs]
        simp only [sq_abs] at h1 h2
        nlinarith [h1.2,h2.2,sq_nonneg (v j x+u x)])
      (hG.const_mul 4) (f := fun _ => (0:ℝ)) (by
        filter_upwards [hv] with x hx
        simpa only [Pi.sub_apply,sub_self,abs_zero,zero_pow (by decide : (2:ℕ)≠0)] using (hx.sub_const (u x)).abs.pow 2)
    simpa using H
  · have H := tendsto_integral_filter_of_dominated_convergence (fun x => 2*G x)
      (Eventually.of_forall fun j => (((hm j).aemeasurable.abs.pow_const p).sub
        (hu.aemeasurable.abs.pow_const p)).abs.aestronglyMeasurable)
      (by
        filter_upwards [hb] with j hj
        filter_upwards [hj,hbu] with x h1 h2
        change ‖|(|v j x|^p)-(|u x|^p)|‖ ≤ 2*G x
        rw [Real.norm_eq_abs,abs_abs,abs_le]
        constructor <;> linarith [h1.1,h2.1,Real.rpow_nonneg (abs_nonneg (v j x)) p,Real.rpow_nonneg (abs_nonneg (u x)) p])
      (hG.const_mul 2) (f := fun _ => (0:ℝ)) (by
        filter_upwards [hv] with x hx
        simpa using ((hx.abs.rpow_const (Or.inr hp.le)).sub_const (|u x|^p)).abs)
    simpa using H
end HardCap
end

-- Conjectures.Tfc.Tf024.RadialHelly
section
open TfcTf000 CriticalProfile RadialBoundary MeasureTheory Filter Set
open scoped Topology
namespace HardCap
theorem radial_ae_subsequence {N : ℕ} (hn : 1 ≤ N) {v : ℕ → Profile N}
    (hw : ∀ j, Nonempty (WeakRadialWitness (v j))) (hnn : ∀ j, NonnegativeAE (v j))
    (hb : ∀ᶠ j in atTop, ∀ᵐ x ∂lebesgue N, v j x ≤ 2) :
    ∃ (σ : ℕ → ℕ) (F : ℝ → ℝ), StrictMono σ ∧ AntitoneOn F (Ioi 0) ∧
    (∀ r, 0 < r → 0 ≤ F r) ∧
    (∀ᵐ x ∂lebesgue N, Tendsto (fun j => v (σ j) x) atTop (𝓝 (F ‖x‖))) := by
  classical
  let w (j : ℕ) := (hw j).some
  let f (j : ℕ) (r : ℝ) := min 2 ((w j).radial r)
  have hanti j : AntitoneOn (f j) (Ioi 0) := fun _ hx _ hy h => min_le_min le_rfl ((w j).antitone hx hy h)
  have hpos j r (hr : 0 < r) : 0 ≤ f j r := le_min (by norm_num) ((w j).nonnegative r hr)
  obtain ⟨σ,hσ,F,hF,hFpos,hcount,hl⟩ := positive_radius_helly_subsequence hanti hpos
    (fun r _ => ⟨2,fun j => min_le_left _ _⟩)
  refine ⟨σ,F,hσ,hF,hFpos,?_⟩
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hnz : ∀ᵐ x ∂lebesgue N, x ≠ (0:Space N) := volume.ae_ne _
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hb
  have he : ∀ᵐ x ∂lebesgue N, ∀ j, J ≤ j → v j x=f j ‖x‖ := by
    apply ae_all_iff.2
    intro j
    by_cases hj : J ≤ j
    · filter_upwards [(w j).ae_eq,hJ j hj] with x hx hbx hjs
      exact hx.trans (min_eq_right (hx ▸ hbx)).symm
    · exact ae_of_all _ fun _ hh => (hj hh).elim
  filter_upwards [he,hnz,ae_norm_not_mem_countable hn hcount] with x hx hz hcont
  have hr := norm_pos_iff.mpr hz
  apply (hl _ hr (by by_contra H; exact hcont ⟨hr,H⟩)).congr'
  filter_upwards [hσ.tendsto_atTop.eventually_ge_atTop J] with j hj using (hx _ hj).symm
end HardCap
end

-- Conjectures.Tfc.Tf024.CompactSubsequence
section
open TfcTf000 RadialBoundary MeasureTheory Filter Set
open scoped Topology
namespace HardCap
theorem centered_witness {N : ℕ} {v : Profile N} (hn : NonnegativeAE v)
    (h : ∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ v =ᵐ[lebesgue N] fun x => f ‖x‖) :
    Nonempty (WeakRadialWitness v) := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨{radial := fun r => max 0 (f r)
           antitone := fun _ hx _ hy hxy => max_le_max le_rfl (hf (Set.mem_Ioi.mp hx).le (Set.mem_Ioi.mp hy).le hxy)
           nonnegative := fun _ _ => le_max_left _ _
           ae_eq := ?_}⟩
  filter_upwards [he,hn] with x hx hnx
  rw [←hx,max_eq_right hnx]

theorem compact_subsequence {N : ℕ} {α p : ℝ} (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (hp : 1+α/N < p) (hp2 : p < 2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j))
    (hw : ∀ j, Nonempty (WeakRadialWitness (v j))) (hc : ∀ j, Continuous (v j)) :
    ∃ (σ : ℕ → ℕ) (F : ℝ → ℝ), StrictMono σ ∧ AntitoneOn F (Ioi 0) ∧
      (∀ᵐ x ∂lebesgue N, Tendsto (fun j => v (σ j) x) atTop (𝓝 (F ‖x‖))) ∧
      Tendsto (fun j => ∫ x, |v (σ j) x-F ‖x‖|^2 ∂lebesgue N) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x, |(|v (σ j) x|^p)-(|F ‖x‖|^p)| ∂lebesgue N) atTop (𝓝 0) := by
  obtain ⟨G,hG,hb⟩ := integrable_envelope hn ha han hp hp2 hq hg hw
  have hcap := eventual_cap hn ha han hp hp2 hq hg 1 zero_lt_one
  obtain ⟨σ,F,hσ,hF,_,hlim⟩ := radial_ae_subsequence hn hw (fun j => (hg j).isSolution.2.1)
    (by simpa only [one_add_one_eq_two] using hcap)
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp0 : 0<p := by linarith [div_pos ha hn0]
  exact ⟨σ,F,hσ,hF,hlim,integral_power_differences hp0 hG
    (fun j => (hc (σ j)).aestronglyMeasurable) hlim (hσ.tendsto_atTop.eventually hb)⟩
end HardCap
end

-- Conjectures.Tfc.Tf024.FieldDifference
section
open TfcTf000 PotentialRegularity SmallSetInteraction MeasureTheory Filter Set
open scoped Topology
namespace HardCap
theorem clipped_diff_bound {N : ℕ} {α δ : ℝ} (ha : 0<α) (han : α<N) (hd : 0<δ)
    {f g : Profile N} (hf : Integrable f (lebesgue N)) (hg : Integrable g (lebesgue N)) (x : Space N) :
    ‖clippedPotential N α δ f x-clippedPotential N α δ g x‖ ≤
      (rieszConstant N α*δ^(α-(N:ℝ)))*(∫ y, |f y-g y| ∂lebesgue N) := by
  let K := rieszConstant N α*δ^(α-(N:ℝ))
  unfold clippedPotential
  rw [←integral_sub (clippedPotential_row_integrable ha han hd hf x)
    (clippedPotential_row_integrable ha han hd hg x), ←integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun _ => norm_nonneg _
  · exact (hf.sub hg).norm.const_mul K
  · apply ae_of_all
    intro y
    dsimp only
    rw [←mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right (clippedKernel_norm_le ha han hd _) (norm_nonneg _)
theorem field_diff_bound {N : ℕ} (hn : 1≤N) {α δ M : ℝ} (ha : 0<α) (han : α<N)
    (hd : 0<δ) (hM : 0≤M) {f g : Profile N} (hf : Integrable f (lebesgue N)) (hg : Integrable g (lebesgue N))
    (hb : ∀ᵐ y ∂lebesgue N, ‖f y‖≤M ∧ ‖g y‖≤M) (x : Space N) :
    ‖densityPotential N α f x-densityPotential N α g x‖ ≤
      2*(M*δ^α*kernelMassOne N α)+(rieszConstant N α*δ^(α-(N:ℝ)))*(∫ y, |f y-g y| ∂lebesgue N) := by
  have he {r : Profile N} (hr : Integrable r (lebesgue N)) (hb' : ∀ᵐ y ∂lebesgue N, ‖r y‖≤M) :=
    (densityPotential_clipped_error hn ha han hr (x0:=x) (R:=2*δ) (by positivity) hM
      (hb'.mono fun _ hy _ => hy) hd (by linarith) (x:=x) (by rw [dist_self]; linarith)).2
  have h1 := he hf (hb.mono fun _ h => h.1)
  have h2 := he hg (hb.mono fun _ h => h.2)
  have h3 := clipped_diff_bound ha han hd hf hg x
  rw [←dist_eq_norm] at h1 h2 h3 ⊢
  linarith [dist_triangle (densityPotential N α f x) (clippedPotential N α δ f x) (densityPotential N α g x),
    dist_triangle_right (clippedPotential N α δ f x) (densityPotential N α g x) (clippedPotential N α δ g x)]
end HardCap
end

-- Conjectures.Tfc.Tf024.UniformDensityField
section
open TfcTf000 PotentialRegularity SmallSetInteraction MeasureTheory Filter
open scoped Topology
namespace HardCap
theorem density_field_uniform {N : ℕ} (hn : 1≤N) {α M : ℝ} (ha : 0<α) (han : α<N)
    (hM : 0≤M) {f : ℕ → Profile N} {g : Profile N} (hg : Integrable g (lebesgue N))
    (hf : ∀ᶠ j in atTop, Integrable (f j) (lebesgue N))
    (hb : ∀ᶠ j in atTop, ∀ᵐ y ∂lebesgue N, ‖f j y‖≤M ∧ ‖g y‖≤M)
    (hl : Tendsto (fun j => ∫ y, |f j y-g y| ∂lebesgue N) atTop (𝓝 0)) :
    TendstoUniformly (fun j => densityPotential N α (f j)) (densityPotential N α g) atTop := by
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  let A := kernelMassOne N α
  have hcont : ContinuousAt (fun d : ℝ => 2*(M*d^α*A)) 0 :=
    ((((Real.continuous_rpow_const ha.le).const_mul M).mul_const A).const_mul 2).continuousAt
  obtain ⟨r,hr,hrε⟩ := Metric.continuousAt_iff.1 hcont (ε/2) (half_pos hε)
  let d := r/2
  have hd : 0<d := half_pos hr
  have hsmall := hrε (x:=d) (by rw [dist_zero_right,Real.norm_of_nonneg hd.le]; dsimp [d]; linarith)
  have hnear : 2*(M*d^α*A)<ε/2 := by
    simp only [Real.zero_rpow ha.ne',mul_zero,zero_mul,dist_zero_right,Real.norm_eq_abs] at hsmall
    exact (le_abs_self _).trans_lt hsmall
  let C := rieszConstant N α*d^(α-(N:ℝ))
  have hl' : Tendsto (fun j => C*(∫ y, |f j y-g y| ∂lebesgue N)) atTop (𝓝 0) := by simpa using hl.const_mul C
  filter_upwards [hf,hb,hl'.eventually_lt_const (half_pos hε)] with j hj hb' hjε x
  have hbound := field_diff_bound hn ha han hd hM hj hg hb' x
  rw [dist_comm,dist_eq_norm]
  exact hbound.trans_lt (by change 2*(M*d^α*A)+C*(∫ y, |f j y-g y| ∂lebesgue N)<ε; linarith)
end HardCap
end

-- Conjectures.Tfc.Tf024.StrongNorm
section
open MeasureTheory Filter
open scoped Topology
namespace HardCap
theorem strong_of_integrals {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℝ} (hr : 0<r) {f : ℕ → X → ℝ}
    (hm : ∀ᶠ j in atTop, MemLp (f j) (ENNReal.ofReal r) μ)
    (hl : Tendsto (fun j => ∫ x, |f j x|^r ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) (ENNReal.ofReal r) μ) atTop (𝓝 0) := by
  have hp : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hl.rpow_const (Or.inr (inv_pos.mpr hr).le))
  have hlim' : Tendsto (fun j => ENNReal.ofReal ((∫ x, |f j x|^r ∂μ)^r⁻¹)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow (inv_pos.mpr hr).ne',Function.comp_def] using hlim
  apply hlim'.congr'
  filter_upwards [hm] with j hj
  simpa only [ENNReal.toReal_ofReal hr.le,Real.norm_eq_abs] using
    (hj.eLpNorm_eq_integral_rpow_norm hp ENNReal.ofReal_ne_top).symm
end HardCap
end

-- Conjectures.Tfc.Tf024.NormAndField
section
open TfcTf000 PotentialRegularity SmallSetInteraction MeasureTheory Filter
open scoped Topology
namespace HardCap
theorem norm_and_field {N : ℕ} (hn : 1≤N) {α p : ℝ} (ha : 0<α) (han : α<N) (hp : 0<p)
    {v : ℕ → Profile N} {u G : Profile N} (hG : Integrable G (lebesgue N))
    (hm : ∀ j, AEStronglyMeasurable (v j) (lebesgue N))
    (hv : ∀ᵐ x ∂lebesgue N, Tendsto (fun j => v j x) atTop (𝓝 (u x)))
    (hb : ∀ᶠ j in atTop, ∀ᵐ x ∂lebesgue N, |v j x|^p≤G x ∧ |v j x|^2≤G x)
    {M : ℝ} (hM : 0≤M) (hcap : ∀ᶠ j in atTop, ∀ᵐ x ∂lebesgue N, |v j x|^p≤M) :
    let ρ := fun x => |u x|^p
    let f := fun j x => |v j x|^p
    Tendsto (fun j => eLpNorm (fun x => v j x-u x) (ENNReal.ofReal 2) (lebesgue N)) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun x => f j x-ρ x) (ENNReal.ofReal 1) (lebesgue N)) atTop (𝓝 0) ∧
    TendstoUniformly (fun j => densityPotential N α (f j)) (densityPotential N α ρ) atTop := by
  intro ρ f
  have hu := aestronglyMeasurable_of_tendsto_ae atTop hm hv
  have hbu := bound_limit_powers hp hv hb
  obtain ⟨h2,h1⟩ := integral_power_differences hp hG hm hv hb
  have props {t : Profile N} (ht : AEStronglyMeasurable t (lebesgue N))
      (hb' : ∀ᵐ x ∂lebesgue N, |t x|^p≤G x ∧ |t x|^2≤G x) :
      MemLp t (ENNReal.ofReal 2) (lebesgue N) ∧ Integrable (fun x => |t x|^p) (lebesgue N) := by
    constructor
    · apply (integrable_norm_rpow_iff ht (by norm_num : ENNReal.ofReal 2 ≠ 0) ENNReal.ofReal_ne_top).1
      simp only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤2),Real.rpow_two,Real.norm_eq_abs]
      exact hG.mono' ((ht.aemeasurable.abs.pow_const (2:ℕ)).aestronglyMeasurable)
        (hb'.mono fun x h => by simpa only [Real.norm_of_nonneg (sq_nonneg |t x|)] using h.2)
    · exact hG.mono' ((ht.aemeasurable.abs.pow_const p).aestronglyMeasurable)
        (hb'.mono fun x h => by simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg (t x)) p)] using h.1)
  have pu := props hu hbu
  have pv := hb.mono fun j h => props (hm j) h
  refine ⟨strong_of_integrals (by norm_num : (0:ℝ)<2) (pv.mono fun j h => h.1.sub pu.1)
    (by simpa only [Real.rpow_two] using h2),?_,?_⟩
  · apply strong_of_integrals (by norm_num)
    · filter_upwards [pv] with j hj
      simpa [memLp_one_iff_integrable,f,ρ,Pi.sub_def] using (hj.2.sub pu.2)
    · simpa [f,ρ] using h1
  · have hρcap : ∀ᵐ x ∂lebesgue N, |u x|^p≤M := by
      obtain ⟨J,hJ⟩ := eventually_atTop.1 hcap
      have hall := ae_all_iff.2 (fun j : ℕ => hJ (max j J) (le_max_right _ _))
      filter_upwards [hall,hv] with x hx hl
      exact le_of_tendsto (hl.abs.rpow_const (Or.inr hp.le)) ((eventually_ge_atTop J).mono fun j hj =>
        by simpa [max_eq_left hj] using hx j)
    apply density_field_uniform hn ha han hM pu.2 (pv.mono fun _ h => h.2) _ h1
    filter_upwards [hcap] with j hj
    filter_upwards [hj,hρcap] with x hx hy
    simpa [f,ρ,Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)] using And.intro hx hy
end HardCap
end

-- Conjectures.Tfc.Tf024.FrozenCompact
section
open TfcTf000 RadialBoundary MeasureTheory Filter Set
open scoped Topology
namespace HardCap
theorem frozen_compact {N : ℕ} {α p : ℝ} (hN : 2≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} {g : ℕ → Profile N} (hq : Tendsto q atTop atTop)
    (hg : ∀ j, 2*N*p/((N:ℝ)+α)<q j ∧ frozenGround N α p (q j) (g j)) :
    ∃ (z : ℕ → Space N) (v : ℕ → Profile N) (s : ℕ → ℕ) (u : Profile N),
    (∀ j, (v j =ᵐ[lebesgue N] fun x => g j (x+z j)) ∧ Continuous (v j) ∧
      (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ v j =ᵐ[lebesgue N] fun x => f ‖x‖)) ∧
    Tendsto (fun j => v j 0) atTop (𝓝 1) ∧ StrictMono s ∧
    (∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j)) ∧ (∀ j x, 0<v j x) ∧
    (∀ᵐ x ∂lebesgue N, Tendsto (fun j => v (s j) x) atTop (𝓝 (u x))) ∧
    Tendsto (fun j => eLpNorm (fun x => v (s j) x-u x) (ENNReal.ofReal 2) (lebesgue N)) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun x => |v (s j) x|^p-|u x|^p) (ENNReal.ofReal 1) (lebesgue N)) atTop (𝓝 0) ∧
    TendstoUniformly (fun j => potential ⟨N,α,p,q (s j)⟩ (v (s j))) (potential ⟨N,α,p,0⟩ u) atTop := by
  obtain ⟨z,v,hr,hpeak,hground,hpos⟩ := frozen_center_peak hN ha han hp hp2 hq hg
  have hw j := centered_witness (hground j).isSolution.2.1 (hr j).2.2
  have hn : 1≤N := by omega
  have han' := han.trans_le (min_le_right _ _)
  have hb := eventual_cap hn ha han' hp hp2 hq hground 1 zero_lt_one
  have hb2 : ∀ᶠ j in atTop, ∀ᵐ x ∂lebesgue N, v j x≤2 := by simpa only [one_add_one_eq_two] using hb
  obtain ⟨s,F,hs,_,_,hv⟩ := radial_ae_subsequence hn hw (fun j => (hground j).isSolution.2.1) hb2
  obtain ⟨G,hG,hbG⟩ := integrable_envelope hn ha han' hp hp2 hq hground hw
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp0 : 0<p := by linarith [div_pos ha hn0]
  have hM : 0 ≤ (2:ℝ)^p := by positivity
  refine ⟨z,v,s,fun x => F ‖x‖,hr,hpeak,hs,hground,hpos,hv,?_⟩
  apply norm_and_field hn ha han' hp0 hG (fun j => (hr (s j)).2.1.aestronglyMeasurable)
    hv (hs.tendsto_atTop.eventually hbG) hM
  filter_upwards [hs.tendsto_atTop.eventually hb2] with j hj
  filter_upwards [hj] with x hx
  rw [abs_of_pos (hpos _ _)]
  exact Real.rpow_le_rpow (hpos _ _).le hx hp0.le
end HardCap
end

-- Conjectures.Tfc.Tf024.LimitIdentification
section
open TfcTf000 Filter MeasureTheory
open scoped Topology
namespace HardCap
theorem identify_profile {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j))
    (hc : ∀ j, Continuous (v j)) (hpos : ∀ j x, 0<v j x) {u₀ : Profile N}
    (hlim : ∀ᵐ x ∂lebesgue N, Tendsto (fun j => v j x) atTop (𝓝 (u₀ x)))
    (hpeak : Tendsto (fun j => v j 0) atTop (𝓝 1))
    (hV : TendstoUniformly (fun j => potential ⟨N,α,p,q j⟩ (v j)) (potential ⟨N,α,p,0⟩ u₀) atTop) :
    ∃ u V : Profile N, u =ᵐ[lebesgue N] u₀ ∧ Continuous V ∧ Continuous u ∧ u 0=1 ∧
      (∀ x, u x=min ((V x)^(1/(2-p))) 1 ∧ V x=potential ⟨N,α,p,0⟩ u x) ∧
      TendstoUniformly v u atTop ∧ TendstoUniformly (fun j x => (v j x)^p) (fun x => (u x)^p) atTop ∧
      TendstoUniformly (fun j => potential ⟨N,α,p,q j⟩ (v j)) V atTop := by
  let V := potential ⟨N,α,p,0⟩ u₀
  let u := fun x => min ((V x)^(1/(2-p))) 1
  obtain ⟨hcv,hcu,hul,hrl⟩ := profile_uniform hn ha han hp hp2 hq hg hc hpos hV
  have he : u =ᵐ[lebesgue N] u₀ := hlim.mono fun x hx => tendsto_nhds_unique (hul.tendsto_at x) hx
  refine ⟨u,V,he,hcv,hcu,tendsto_nhds_unique (hul.tendsto_at 0) hpeak,?_,hul,hrl,hV⟩
  intro x
  refine ⟨rfl,integral_congr_ae ?_⟩
  filter_upwards [he] with y hy
  change rieszKernel N α (x-y)*|u₀ y|^p=rieszKernel N α (x-y)*|u y|^p
  rw [hy]
end HardCap
end

-- Conjectures.Tfc.Tf024.ExcessMass
section
open MeasureTheory
namespace HardCap
theorem excess_identity {p u V : ℝ} (hp : p<2) (hV : 0≤V)
    (hu : u=min (V^(1/(2-p))) 1) : max (V-1) 0=V*|u|^p-|u|^2 := by
  have ha := sub_pos.mpr hp
  have hb := one_div_pos.mpr ha
  rcases le_total V 1 with h | h
  · have hs := Real.rpow_le_one hV h hb.le
    rw [min_eq_left hs] at hu
    have hn : 0≤u := hu ▸ Real.rpow_nonneg hV _
    rw [max_eq_right (sub_nonpos.mpr h),abs_of_nonneg hn]
    have he : u^(2-p)=V := by
      rw [hu,←Real.rpow_mul hV,one_div_mul_cancel ha.ne',Real.rpow_one]
    by_cases hz : u=0
    · have : V=0 := by simpa [hz,Real.zero_rpow ha.ne'] using he.symm
      simp [hz,this]
    · rw [←he,←Real.rpow_add (lt_of_le_of_ne hn (Ne.symm hz)),sub_add_cancel,Real.rpow_two,sub_self]
  · have hs := Real.one_le_rpow h hb.le
    rw [min_eq_right hs] at hu
    simp [hu,max_eq_left (sub_nonneg.mpr h)]
theorem integral_excess {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ} (hp : p<2) {u V : X → ℝ} (hv : ∀ x, 0≤V x)
    (hu : ∀ x, u x=min ((V x)^(1/(2-p))) 1)
    (hD : Integrable (fun x => V x*|u x|^p) μ) (hA : Integrable (fun x => |u x|^2) μ) :
    (∫ x, max (V x-1) 0 ∂μ)=(∫ x, V x*|u x|^p ∂μ)-(∫ x, |u x|^2 ∂μ) := by
  simp_rw [excess_identity hp (hv _) (hu _)]
  exact integral_sub hD hA
end HardCap
end

end TF075Prior
