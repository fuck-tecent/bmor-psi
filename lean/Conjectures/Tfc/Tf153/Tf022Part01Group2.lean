import Conjectures.Tfc.Tf153.Tf000Group1
import Conjectures.Tfc.Tf153.Tf022Part01Group1
import Conjectures.Tfc.Tf153.Tf039Group1
import Conjectures.Tfc.Tf153.Tf039Group5
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/- Adapted from TF-022-05, TBBnozomi (0ff01d8b9), Apache-2.0.
   Module paths and outer namespace adjusted for TF-153. -/

/- Adapted for TF-022-05 from lmhy006, TF-022-02 (7181827ae), Apache-2.0.
   Only the module paths and enclosing namespace have been changed. -/
/- From goldbach-proofs, Tf022Part01 by team109 (f3a5992f2), Apache-2.0.
   Local adaptation for TF-022-02 groups the cited files in a separate namespace. -/
namespace TF153Prior
-- Conjectures.Tfc.Tf022Part01.FixedProfileCompact
section
open TfcTf000 SmallSetInteraction PotentialRegularity MeasureTheory Filter Set HardCap
open scoped Topology
namespace CriticalScale
set_option maxHeartbeats 800000 in
theorem fixed_profile_compact {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 2<p) {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hq : Tendsto q atTop (𝓝 (2*N*p/((N:ℝ)+α)))) (hqr : ∀ j, 2*N*p/((N:ℝ)+α)<q j)
    (hg : ∀ j, frozenGround N α p (q j) (u j)) (z : ℕ → Space N) (v : ℕ → Profile N) (R : ℕ → ℝ)
    (hwit : ∀ j, CenteredWitness ⟨N,α,p,q j⟩ (u j) (z j) (v j) (R j)) :
    let M := fun j => essSup (u j) (lebesgue N)
    let l := fun j => (M j)^((q j-2*p)/α);
      (∀ j, (v j =ᵐ[lebesgue N] fun x => u j (x+z j)) ∧
      (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, v j x=f ‖x‖) ∧ v j 0=M j ∧
      0<R j ∧ (∀ x, ‖x‖<R j → 0<v j x) ∧ (∀ x, R j≤‖x‖ → v j x=0)) ∧
      Tendsto M atTop atTop ∧ Tendsto l atTop (𝓝 0) ∧
      Tendsto (fun j => (M j)^(2-q j)) atTop (𝓝 0) ∧ Tendsto (fun j => R j/l j) atTop atTop ∧
      ∃ (W : C(Space N,ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧ W 0=1 ∧
        TendstoLocallyUniformly (fun n => densityPotential N α
          (absPow p (fun x => v (φ n) (l (φ n) • x)/M (φ n)))) W atTop ∧
        TendstoLocallyUniformly (fun n x => v (φ n) (l (φ n) • x)/M (φ n))
          (fun x => (W x)^((2*N*p/((N:ℝ)+α)-p)⁻¹)) atTop := by
  intro M l
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have haN := han.trans_le (min_le_right _ _)
  have hratio := (div_lt_one hn0).mpr haN
  let a := fun j => (⟨N,α,p,q j⟩ : Parameters)
  have hg' j : IsGroundState (a j) (u j) := from_frozen_one hn ha han (by linarith) (hqr j) (hg j)
  have ht (j : ℕ) := (hwit j).1
  have hr (j : ℕ) := (hwit j).2.1
  have hc (j : ℕ) := (hwit j).2.2.1
  have hR (j : ℕ) := (hwit j).2.2.2.1
  have hpos (j : ℕ) := (hwit j).2.2.2.2.1
  have htail (j : ℕ) := (hwit j).2.2.2.2.2.1
  have hgs (j : ℕ) := (hwit j).2.2.2.2.2.2.1
  have hM' (j : ℕ) := (hwit j).2.2.2.2.2.2.2.1
  have hbd (j : ℕ) := (hwit j).2.2.2.2.2.2.2.2.1
  have hfloor (j : ℕ) := (hwit j).2.2.2.2.2.2.2.2.2
  obtain ⟨hMt,hlt,hμ⟩ := frozen_three_limits hn ha han hp hq hqr hg
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hMt.eventually_ge_atTop 1)
  let k (n : ℕ) := J+n
  have hk (n : ℕ) : 1≤essSup (v (k n)) (lebesgue N) := by
    rw [hM' (k n)]
    exact hJ _ (Nat.le_add_right _ _)
  obtain ⟨W,ψ,hψ,hW⟩ := ground_field_compact hn ha haN hp rfl (fun n => q (k n)) (fun n => v (k n))
    (fun n => hqr (k n)) (fun n => hgs (k n)) (fun n => ⟨_,hR (k n),htail (k n)⟩) hk
  have hM j : 0<M j := (peak_ae_bound (hg' j)).2
  have hl j : 0<l j := Real.rpow_pos_of_pos (hM j) _
  let w := fun j (x : Space N) => v j (l j • x)/M j
  have hRad : Tendsto (fun j => R j/l j) atTop atTop := by
    let ρ := fun j => absPow p (w j)
    have hcap j : ∀ᵐ x ∂lebesgue N, v j x≤M j := by
      rw [show M j=essSup (v j) (lebesgue N) from (hM' j).symm]
      exact (peak_ae_bound (hgs j)).1
    have hdata j := density_inputs (a:=a j) (hgs j) (hR j) (htail j) (hl j) (hcap j) (hM j)
    have hpeak j : ∃ x, 1/2≤potential (a j) (w j) x := by
      have H := peak_field_floor (a:=a j) (hgs j)
      dsimp only at H
      rw [hM' j] at H; exact H
    letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
    choose y hy using fun j => exists_norm_eq (Space N) (hR j).le
    let x := fun j => (l j)⁻¹ • y j
    have hx j : ‖x j‖=R j/l j := by
      simp only [x,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hl j)).le,hy,div_eq_mul_inv,mul_comm]
    apply radius_diverges_of_edge hn ha haN (ρ:=ρ) (fun j => (hdata j).1) (fun j => (hdata j).2.1)
      hpeak (fun j => ae_of_all _ (hdata j).2.2) hx
    have hpr : p<2*N*p/((N:ℝ)+α) := by
      rw [lt_div_iff₀ (add_pos hn0 ha)]
      nlinarith [mul_pos (by linarith : 0<p) (sub_pos.mpr haN)]
    apply (edge_field_tends_zero hp hpr hq hMt).congr'
    refine Eventually.of_forall fun j => ?_
    change _=potential (a j) (w j) (x j)
    rw [show potential (a j) (w j) (x j)=(M j)^(p-q j)*potential (a j) (v j) (l j • x j) from
      peak_scale_field (a j) (v j) (hM j) ha (x j)]
    have hxy : l j • x j=y j := by dsimp only [x]; rw [smul_smul,mul_inv_cancel₀ (hl j).ne',one_smul]
    rw [hxy,hbd j (y j) (hy j)]
  let V := fun n => densityPotential N α (scaledSource α p (q (k n)) (v (k n)))
  have hvcont (n : ℕ) : Continuous (V n) := continuous_iff_continuousAt.mpr fun x₀ => by
    apply Metric.continuousAt_iff.mpr
    intro ε he
    obtain ⟨d,hd,h⟩ := ground_field_rows hn ha haN hp rfl (fun n => q (k n)) (fun n => v (k n))
      (fun n => hqr (k n)) (fun n => hgs (k n)) (fun n => ⟨_,hR (k n),htail (k n)⟩) hk x₀ he
    exact ⟨d,hd,fun x hx => h x hx n⟩
  refine ⟨fun j => ⟨ht j,hr j,hc j,hR j,hpos j,htail j⟩,hMt,hlt,hμ,hRad,W,k ∘ ψ,
    (show StrictMono k from fun a b h => Nat.add_lt_add_left h J).comp hψ,?_,?_,?_⟩
  · have hv0 (n : ℕ) : V n 0=(M (k n))^(2-q (k n))+1 := by
      have h0 : v (k n) 0=essSup (v (k n)) (lebesgue N) := (hc (k n)).trans (hM' (k n)).symm
      have hh := center_field_value (hgs (k n)) h0 (hr (k n)) (hvcont n).continuousAt
      change V n 0=(essSup (v (k n)) (lebesgue N))^(2-q (k n))+1 at hh
      rw [hM' (k n)] at hh
      exact hh
    have hpoint : Tendsto (fun n => V (ψ n) 0) atTop (𝓝 (W 0)) :=
      hW.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (0 : Space N))
    have hφ : StrictMono (k ∘ ψ) := (show StrictMono k from fun a b h => Nat.add_lt_add_left h J).comp hψ
    have hlim : Tendsto (fun n => V (ψ n) 0) atTop (𝓝 (0+1 : ℝ)) := by
      simp_rw [hv0]
      exact (hμ.comp hφ.tendsto_atTop).add_const 1
    simpa only [zero_add] using tendsto_nhds_unique hpoint hlim
  · have heq (j : ℕ) : essSup (v j) (lebesgue N)=essSup (u j) (lebesgue N) := hM' j
    simpa only [Function.comp_def,scaledSource,heq,hM',M,l] using hW
  · let φ := k ∘ ψ
    have hφ : StrictMono φ := (show StrictMono k from fun a b h => Nat.add_lt_add_left h J).comp hψ
    let r := 2*N*p/((N:ℝ)+α)
    have hpr : p<r := by
      dsimp [r]; rw [lt_div_iff₀ (add_pos hn0 ha)]
      nlinarith [mul_pos (by linarith : 0<p) (sub_pos.mpr haN)]
    have hnon j x : 0≤w j x := by
      apply div_nonneg _ (hM j).le
      by_cases h : ‖l j • x‖<R j
      · exact (hpos j _ h).le
      · rw [htail j _ (le_of_not_gt h)]
    have hcmp n : ∀ x, ‖x‖<R (φ n)/l (φ n) → (w (φ n) x)^(q (φ n)-p)≤V (ψ n) x ∧
        V (ψ n) x≤(w (φ n) x)^(q (φ n)-p)+interiorError (M (φ n)) p (q (φ n)) := by
      let j := φ n
      have h0 : v j 0=essSup (v j) (lebesgue N) := (hc j).trans (hM' j).symm
      have h := interior_error (hgs j) hp (hR j) h0 (hr j) (hpos j) (htail j) (hfloor j) (hvcont (ψ n))
      have hEq : V (ψ n)=potential (a j) (w j) := by
        change densityPotential N α (scaledSource α p (q j) (v j))=_
        unfold scaledSource
        rw [hM' j]; rfl
      rw [hEq]
      dsimp only at h
      rw [hM' j] at h
      exact h
    exact recover_profile W.continuous hW (fun n => hnon (φ n)) ((hq.sub_const p).comp hφ.tendsto_atTop)
      (sub_pos.mpr hpr) (fun n => sub_pos.mpr (hpr.trans (hqr (φ n)))) (hRad.comp hφ.tendsto_atTop)
      ((error_tendsto hp hpr hq hMt).comp hφ.tendsto_atTop) hcmp
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.CriticalTrialAmplitude
section
open TfcTf000 Filter Topology
namespace CriticalScale
theorem critical_amplitude_restoration {N α p r A B D c : ℝ} (hα : 0<α) (hN : 0<N)
    (hr : r=2*N*p/(N+α)) (hc : 0<c) (hp : 0<p) (hA : 0≤A) (hB : 0<B) (hD : 0<D) :
    Restoration.restoredEnergy N α p (c^(2:ℝ)*A/2+c^r*B/r) (c^(2*p)*D)=
      Restoration.restoredEnergy N α p (c^(2-r)*A/2+B/r) D := by
  let L := c^(2-r)*A/2+B/r
  have hr0 : 0<r := hr ▸ div_pos (by positivity) (add_pos hN hα)
  have hL : 0<L := add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg (Real.rpow_nonneg hc.le _) hA) two_pos.le) (div_pos hB hr0)
  have hlocal : c^(2:ℝ)*A/2+c^r*B/r=c^r*L := by
    dsimp [L]
    have he : c^r*c^(2-r)=c^(2:ℝ) := by rw [←Real.rpow_add hc]; congr 1; ring
    linear_combination -(A/2)*he
  let T := Restoration.restoringRatio N α p L D
  have hratio : Restoration.restoringRatio N α p (c^r*L) (c^(2*p)*D)=c^(r-2*p)*T := by
    unfold T Restoration.restoringRatio
    rw [Real.rpow_sub hc]
    field_simp [(Real.rpow_pos_of_pos hc (2*p)).ne',(add_pos hN hα).ne',hD.ne'] <;> ring
  have hex : r+(r-2*p)*(N/α)=0 := by rw [hr]; field_simp; ring
  have hcancel : c^r*(c^(r-2*p))^(N/α)=1 := by
    rw [←Real.rpow_mul hc.le,←Real.rpow_add hc,hex,Real.rpow_zero]
  unfold Restoration.restoredEnergy
  rw [hlocal,hratio,Real.mul_rpow (Real.rpow_nonneg hc.le _) (Restoration.restoringRatio_pos hN hα hp hL hD).le]
  change _=α/(N+α)*L*T^(N/α)
  linear_combination (α/(N+α)*L*T^(N/α))*hcancel
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.CappedRecovery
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

-- Conjectures.Tfc.Tf022Part01.CriticalTrialComparison
section
open TfcTf000 HardCap MeasureTheory Filter Topology
namespace CriticalScale
theorem restored_cost_tendsto {ι : Type*} {L : Filter ι} {n α p D a : ℝ} (hn : 0<n) (ha : 0<α)
    (hp : 0<p) (hD : 0<D) (h : 0<a) {C : ι → ℝ} (hc : Tendsto C L (𝓝 a)) :
    Tendsto (fun i => Restoration.restoredEnergy n α p (C i) D) L (𝓝 (Restoration.restoredEnergy n α p a D)) :=
  (hc.const_mul _).mul (((hc.const_mul _).div_const _).rpow_const (Or.inl (Restoration.restoringRatio_pos hn ha hp h hD).ne'))
theorem trial_comparison {N : ℕ} {α p r : ℝ} (hn : 1≤N) (ha : 0<α) (hp : 0<p) (hr2 : 2<r)
    (hr : r=2*N*p/((N:ℝ)+α)) {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ n, r<q n)
    {u : ℕ → Profile N} (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (u n))
    {e : ℝ} (he : Tendsto (fun n => energy ⟨N,α,p,q n⟩ (u n)) atTop (𝓝 e))
    (v : Profile N) (h2 : MemLp v 2 (lebesgue N)) (hv : ∀ᵐ x ∂lebesgue N, |v x|≤1)
    (hnz : NonzeroAE v) (hB : 0<localLq r v) (hD : 0 < interaction ⟨N,α,p,0⟩ v) :
    e≤Restoration.restoredEnergy N α p (localLq r v/r) (interaction ⟨N,α,p,0⟩ v) := by
  let A := massL2 v
  let B := localLq r v
  let D := interaction ⟨N,α,p,0⟩ v
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr0 : 0<r := by linarith
  have hA : 0≤A := integral_nonneg fun _ => sq_nonneg _
  have hqv : Tendsto (fun n => localLq (q n) v) atTop (𝓝 B) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => |v x|^2)
    · exact Eventually.of_forall fun n => (h2.aestronglyMeasurable.aemeasurable.abs.pow_const _).aestronglyMeasurable
    · exact Eventually.of_forall fun n => hv.mono fun x h => by
        change ‖|v x|^(q n)‖≤|v x|^2
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),←Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h (by norm_num) (hr2.trans (hqr n)).le
    · exact h2.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
    · exact ae_of_all _ fun x => tendsto_const_nhds.rpow hq (Or.inr hr0)
  have bound (c : ℝ) (hc : 0<c) :
      e≤Restoration.restoredEnergy N α p (c^(2-r)*A/2+B/r) D := by
    rw [←critical_amplitude_restoration ha hn0 hr hc hp hA hB hD]
    have hC : 0<c^(2:ℝ)*A/2+c^r*B/r := by positivity
    have hD' : 0<c^(2*p)*D := mul_pos (Real.rpow_pos_of_pos hc _) hD
    have ht := ((tendsto_const_nhds.rpow hq (Or.inl hc.ne')).mul hqv).div hq hr0.ne'
    apply le_of_tendsto_of_tendsto he (restored_cost_tendsto hn0 ha hp hD' hC (ht.const_add _))
    apply Eventually.of_forall
    intro n
    let a : Parameters := ⟨N,α,p,q n⟩
    have had : AdmissibleFunction a v := ⟨h2,(capped_power h2 hv (hr2.trans (hqr n)).le).1⟩
    have had' := P2Mass.amplitude_admissible had c
    have hnz' := P2Mass.amplitude_nonzero hnz hc.ne'
    have hi : interaction a (P2Mass.amplitude c v)=c^(2*p)*D := AlphaZero.interaction_amplitude a v hc
    have hh := ground_le_restored_energy (hg n) _ had' hnz' (had'.localEnergy_pos (hg n).isAdmissible hnz') (hi ▸ hD')
    change energy (a) (u n) ≤ Restoration.restoredEnergy N α p (localEnergy a (P2Mass.amplitude c v)) (interaction a (P2Mass.amplitude c v)) at hh
    rw [hi] at hh
    simpa only [a,Pi.div_apply,localEnergy,P2Mass.massL2_amplitude,P2Mass.localLq_amplitude _ _ hc.le,Real.rpow_two,A] using hh
  have hz := tendsto_rpow_neg_atTop (sub_pos.mpr hr2)
  have ht : Tendsto (fun c : ℝ => c^(2-r)*A/2+B/r) atTop (𝓝 (B/r)) := by
    simpa only [neg_sub,zero_mul,zero_div,zero_add] using (((hz.mul_const A).div_const 2).add_const (B/r))
  exact ge_of_tendsto (restored_cost_tendsto hn0 ha hp hD (div_pos hB hr0) ht)
    ((eventually_gt_atTop (0:ℝ)).mono fun c h => bound c h)
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.RadialMomentBound
section
open TfcTf000 MeasureTheory Set
namespace CriticalScale
theorem radial_moment_bound {N : ℕ} {t B : ℝ} (ht : 0<t) {f : Profile N}
    (hnn : ∀ x, 0≤f x) (hm : ∀ {x y}, ‖x‖≤‖y‖ → f y≤f x)
    (hi : Integrable (absPow t f) (lebesgue N)) (hB : localLq t f≤B) {x : Space N} (hx : x≠0) :
    f x ≤ (B/AlphaZero.unitVolume N)^t⁻¹*‖x‖^(-((N:ℝ)/t)) := by
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by unfold lebesgue; infer_instance
  let R := ‖x‖
  have hR : 0<R := norm_pos_iff.mpr hx
  let D := Metric.ball (0 : Space N) R
  have hconst : Integrable (D.indicator (fun _ : Space N => f x^t)) (lebesgue N) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hle : ∀ y, D.indicator (fun _ => f x^t) y ≤ absPow t f y := by
    intro y
    by_cases hy : y∈D
    · rw [indicator_of_mem hy]
      change f x^t≤|f y|^t
      rw [abs_of_nonneg (hnn y)]
      exact Real.rpow_le_rpow (hnn x) (hm (le_of_lt (by simpa [D,R] using hy : ‖y‖<‖x‖))) ht.le
    · rw [indicator_of_notMem hy]; exact Real.rpow_nonneg (abs_nonneg _) _
  have h := (integral_mono hconst hi hle).trans hB
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,CriticalProfile.ball_real_eq hR] at h
  let A := AlphaZero.unitVolume N
  have hA : 0<A := AlphaZero.unitVolume_pos N
  have hmul : f x ^ t * R^N ≤ B/A := (le_div_iff₀ hA).2 (by simpa only [A,mul_assoc,mul_left_comm,mul_comm] using h)
  have hh := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (hnn x) _) (pow_nonneg hR.le _)) hmul (inv_nonneg.mpr ht.le)
  rw [Real.mul_rpow (Real.rpow_nonneg (hnn x) _) (pow_nonneg hR.le _),Real.rpow_rpow_inv (hnn x) ht.ne',
    ← Real.rpow_natCast R N,←Real.rpow_mul hR.le,←div_eq_mul_inv] at hh
  rw [Real.rpow_neg (norm_nonneg x),← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hR _)).2 hh
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.PowerWeights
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

-- Conjectures.Tfc.Tf022Part01.UnitMajorant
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

-- Conjectures.Tfc.Tf022Part01.UnitIntegral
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

-- Conjectures.Tfc.Tf022Part01.ScaledIntegral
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

-- Conjectures.Tfc.Tf022Part01.RieszLimitRows
section
open TfcTf000 HardCap SmallSetInteraction MeasureTheory Filter Set Topology
namespace CriticalScale
theorem row_majorant {N : ℕ} (hn : 1≤N) {α d C : ℝ} (ha : 0<α) (han : α<N) (hd : α<d)
    (hdN : d<N) (hC : 0≤C) (x : Space N) : ∃ G : Profile N, Integrable G (lebesgue N) ∧
    ∀ y : Space N, y≠0 → ∀ z : ℝ, 0≤z → z≤1 → z≤C*‖y‖^(-d) → ‖rieszKernel N α (x-y)*z‖≤G y := by
  let k := (N:ℝ)-α
  let c := rieszConstant N α
  have hc : 0≤c := (rieszConstant_pos ha han).le
  have hk : 0<k := sub_pos.mpr han
  have hkN : k<N := sub_lt_self _ ha
  have hsum : (N:ℝ)<k+d := by dsimp [k]; linarith
  have he : α-(N:ℝ) = -k := by dsimp [k]; ring
  by_cases hx : x=0
  · subst x
    refine ⟨fun y => c*innerWeight k 1 y+(c*C)*outerWeight (k+d) y,
      ((inner_weight_integrable hn hkN 1).const_mul c).add ((outer_weight_integrable hn hsum).const_mul (c*C)),?_⟩
    intro y hy z hz hz1 hzC
    rw [Real.norm_of_nonneg (mul_nonneg (rieszKernel_nonneg ha han _) hz),rieszKernel_eq_norm_rpow han,zero_sub]; simp only [norm_neg,he]
    by_cases h : ‖y‖<1
    · have hi : innerWeight k 1 y=‖y‖^(-k) := indicator_of_mem (by simpa using h : y∈Metric.ball 0 1) _
      rw [hi]
      exact (mul_le_of_le_one_right (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg y) _)) hz1).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc hC) (outer_nonneg _ _)))
    · have ho : outerWeight (k+d) y=‖y‖^(-(k+d)) := indicator_of_mem (le_of_not_gt h : ‖y‖∈Ici 1) _
      rw [ho,neg_add,Real.rpow_add (norm_pos_iff.mpr hy)]
      have hb := mul_le_mul_of_nonneg_left hzC (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg y) (-k)))
      change c*_*_≤_
      linarith only [hb, mul_nonneg hc (inner_nonneg k 1 y),show c*‖y‖^(-k)*(C*‖y‖^(-d))=(c*C)*(‖y‖^(-k)*‖y‖^(-d)) by ring]
  · refine ⟨fun y => (c*C)*powerRow k d x y,((scaled_row_integral hn hk (ha.trans hd) hkN hdN hsum hx).1.const_mul _),?_⟩
    intro y _ z hz _ hzC
    rw [Real.norm_of_nonneg (mul_nonneg (rieszKernel_nonneg ha han _) hz),rieszKernel_eq_norm_rpow han,he]
    exact (mul_le_mul_of_nonneg_left hzC (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg _) _))).trans_eq (by unfold powerRow; dsimp only [c]; ring)
theorem density_row_limit {N : ℕ} (hn : 1≤N) {α d C : ℝ} (ha : 0<α) (han : α<N) (hd : α<d)
    (hdN : d<N) (hC : 0≤C) {f : ℕ → Profile N} {g : Profile N}
    (hm : ∀ n, AEStronglyMeasurable (f n) (lebesgue N))
    (hb : ∀ n y, 0≤f n y ∧ f n y≤1) (ht : ∀ᶠ n in atTop, ∀ y, y≠0 → f n y≤C*‖y‖^(-d))
    (hl : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 (g y))) (x : Space N) :
    Tendsto (fun n => densityPotential N α (f n) x) atTop (𝓝 (densityPotential N α g x)) := by
  obtain ⟨G,hG,hbound⟩ := row_majorant hn ha han hd hdN hC x
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hne : ∀ᵐ y ∂lebesgue N, y≠0 := volume.ae_ne _
  apply tendsto_integral_filter_of_dominated_convergence G
  · exact Eventually.of_forall fun n => ((rieszKernel_measurable N α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul (hm n)
  · exact ht.mono fun n h => hne.mono fun y hy => hbound y hy _ (hb n y).1 (hb n y).2 (h y hy)
  · exact hG
  · exact ae_of_all _ fun y => (hl y).const_mul _
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.CriticalRowsIntegrable
section
open TfcTf000 HardCap SmallSetInteraction MeasureTheory Filter Set Topology
namespace CriticalScale
theorem density_row_integrable {N : ℕ} (hn : 1≤N) {α d C : ℝ} (ha : 0<α) (han : α<N) (hd : α<d)
    (hdN : d<N) (hC : 0≤C) {f : ℕ → Profile N} {g : Profile N}
    (hm : ∀ n, AEStronglyMeasurable (f n) (lebesgue N))
    (hb : ∀ n y, 0≤f n y ∧ f n y≤1) (ht : ∀ᶠ n in atTop, ∀ y, y≠0 → f n y≤C*‖y‖^(-d))
    (hl : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 (g y))) (x : Space N) :
    Integrable (fun y => rieszKernel N α (x-y)*g y) (lebesgue N) := by
  obtain ⟨G,hG,hbound⟩ := row_majorant hn ha han hd hdN hC x
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hne : ∀ᵐ y ∂lebesgue N, y≠0 := volume.ae_ne _
  have hgm := aestronglyMeasurable_of_tendsto_ae atTop hm (ae_of_all _ hl)
  apply hG.mono' (((rieszKernel_measurable N α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hgm)
  exact hne.mono fun y hy => le_of_tendsto ((hl y).const_mul (rieszKernel N α (x-y))).norm
    (ht.mono fun n h => hbound y hy _ (hb n y).1 (hb n y).2 (h y hy))
theorem critical_row_integrable {N : ℕ} (hn : 1≤N) {α p r : ℝ} (ha : 0<α) (han : α<N)
    (hp : 0<p) (hr : r=2*N*p/((N:ℝ)+α)) {w : ℕ → Profile N} {b : Profile N}
    (hw : ∀ n y, 0≤w n y ∧ w n y≤1)
    (hmono : ∀ n {x y}, ‖x‖≤‖y‖ → w n y≤w n x)
    (hi : ∀ n, Integrable (absPow p (w n)) (lebesgue N))
    {B : ℝ} (hB : ∀ᶠ n in atTop, localLq r (w n)≤B)
    (hpoint : ∀ y, Tendsto (fun n => w n y) atTop (𝓝 (b y))) (x : Space N) :
    Integrable (fun y => rieszKernel N α (x-y)*absPow p b y) (lebesgue N) := by
  let t := 2*(N:ℝ)/((N:ℝ)+α)
  let d := ((N:ℝ)+α)/2
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have ht : 1<t := by dsimp [t]; rw [lt_div_iff₀ (add_pos hn0 ha)]; linarith
  have ht0 := zero_lt_one.trans ht
  have hpt : p*t=r := by rw [hr]; dsimp [t]; ring
  have hdt : (N:ℝ)/t=d := by dsimp [t,d]; field_simp <;> ring
  let f := fun n => absPow p (w n)
  have hnns n y : 0≤f n y := Real.rpow_nonneg (abs_nonneg _) _
  have hcap n y : f n y≤1 := by
    change |w n y|^p≤1
    rw [abs_of_nonneg (hw n y).1]
    exact Real.rpow_le_one (hw n y).1 (hw n y).2 hp.le
  have hm n {x y : Space N} (h : ‖x‖≤‖y‖) : f n y≤f n x := by
    change |w n y|^p≤|w n x|^p
    rw [abs_of_nonneg (hw n y).1,abs_of_nonneg (hw n x).1]
    exact Real.rpow_le_rpow (hw n y).1 (hmono n h) hp.le
  let C := max 0 ((B/AlphaZero.unitVolume N)^t⁻¹)
  apply density_row_integrable hn ha han (d:=d) (by dsimp [d]; linarith) (by dsimp [d]; linarith) (le_max_left 0 _ : 0≤C)
    (fun n => (hi n).aestronglyMeasurable) (fun n y => ⟨hnns n y,hcap n y⟩)
  · filter_upwards [hB] with n hnB
    have hI : Integrable (absPow t (f n)) (lebesgue N) := by
      apply (hi n).mono' ((hi n).aestronglyMeasurable.aemeasurable.abs.pow_const t).aestronglyMeasurable
      apply ae_of_all
      intro y
      change ‖|f n y|^t‖≤f n y
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),abs_of_nonneg (hnns _ _)]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (hnns n y) (hcap n y) zero_le_one ht.le
    have heq : absPow t (f n)=absPow r (w n) := by
      funext y
      change |f n y|^t=|w n y|^r
      rw [abs_of_nonneg (hnns n y)]
      change (|w n y|^p)^t=_
      rw [←Real.rpow_mul (abs_nonneg _),hpt]
    have hB' : localLq t (f n)≤B := by simpa only [localLq,heq] using (show (∫ y, absPow r (w n) y ∂lebesgue N)≤B from hnB)
    intro y hy
    have H := radial_moment_bound ht0 (hnns n) (fun h => hm n h) hI hB' hy
    rw [hdt] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  · intro y
    exact (hpoint y).abs.rpow_const (Or.inr hp.le)
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.CutoffInteraction
section
open TfcTf000 SmallSetInteraction MeasureTheory Filter Set Topology
namespace CriticalScale
noncomputable def ballCut {N : ℕ} (n : ℕ) (b : Profile N) : Profile N :=
  (Metric.ball (0:Space N) (n:ℝ)).indicator b
theorem ballCut_eventually {N : ℕ} (b : Profile N) (y : Space N) : ∀ᶠ n : ℕ in atTop, ballCut n b y=b y := by
  obtain ⟨m,hm⟩ := exists_nat_gt ‖y‖
  exact (eventually_ge_atTop m).mono fun n hn => indicator_of_mem (by
    simpa using hm.trans_le (Nat.cast_le.mpr hn) : y∈Metric.ball (0:Space N) (n:ℝ)) _
theorem cutoff_interaction {N : ℕ} {α p : ℝ} (ha : 0<α) (han : α<N) (hp : 0<p) (b : Profile N)
    (hm : AEStronglyMeasurable b (lebesgue N))
    (hrow : ∀ x, Integrable (fun y => rieszKernel N α (x-y)*absPow p b y) (lebesgue N))
    (hi : Integrable (fun x => densityPotential N α (absPow p b) x * absPow p b x) (lebesgue N)) :
    Tendsto (fun n => interaction ⟨N,α,p,0⟩ (ballCut n b)) atTop (𝓝 (interaction ⟨N,α,p,0⟩ b)) := by
  let f := absPow p b
  let g := fun n => absPow p (ballCut n b)
  let K := rieszKernel N α
  have hn n y : 0≤g n y := Real.rpow_nonneg (abs_nonneg _) _
  have hkn y : 0≤K y := rieszKernel_nonneg ha han y
  have hcap n y : g n y≤f y := by
    by_cases h : y∈Metric.ball (0:Space N) (n:ℝ)
    · simp [g,f,absPow,ballCut,indicator_of_mem h]
    · simp only [g,f,absPow,ballCut,indicator_of_notMem h,abs_zero,Real.zero_rpow hp.ne']
      exact Real.rpow_nonneg (abs_nonneg _) _
  have hmeas n : AEStronglyMeasurable (g n) (lebesgue N) :=
    ((hm.indicator measurableSet_ball).aemeasurable.abs.pow_const p).aestronglyMeasurable
  have hkg x n : AEStronglyMeasurable (fun y => K (x-y)*g n y) (lebesgue N) :=
    ((rieszKernel_measurable N α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul (hmeas n)
  have hbound x n y : ‖K (x-y)*g n y‖≤K (x-y)*f y := by
    rw [Real.norm_of_nonneg (mul_nonneg (hkn _) (hn _ _))]
    exact mul_le_mul_of_nonneg_left (hcap n y) (hkn _)
  have hlim y : Tendsto (fun n => g n y) atTop (𝓝 (f y)) := by
    apply tendsto_const_nhds.congr'
    exact (ballCut_eventually b y).mono fun n h => congrArg (fun z : ℝ => |z|^p) h.symm
  let V := fun n => densityPotential N α (g n)
  let W := densityPotential N α f
  have hVlim x : Tendsto (fun n => V n x) atTop (𝓝 (W x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => K (x-y)*f y)
    · exact Eventually.of_forall (hkg x)
    · exact Eventually.of_forall fun n => ae_of_all _ (hbound x n)
    · exact hrow x
    · exact ae_of_all _ fun y => (hlim y).const_mul _
  have hVpos n x : 0≤V n x := integral_nonneg fun y => mul_nonneg (hkn _) (hn _ _)
  have hVcap n x : V n x≤W x := integral_mono ((hrow x).mono' (hkg x n) (ae_of_all _ (hbound x n)))
    (hrow x) (fun y => mul_le_mul_of_nonneg_left (hcap n y) (hkn _))
  apply tendsto_integral_filter_of_dominated_convergence (fun x => W x*f x)
  · exact Eventually.of_forall fun n => (densityPotential_aestronglyMeasurable (hmeas n)).mul (hmeas n)
  · apply Eventually.of_forall
    intro n
    apply ae_of_all
    intro x
    change ‖V n x*g n x‖≤_
    rw [Real.norm_of_nonneg (mul_nonneg (hVpos n x) (hn n x))]
    exact mul_le_mul (hVcap n x) (hcap n x) (hn n x) ((hVpos n x).trans (hVcap n x))
  · exact hi
  · exact ae_of_all _ fun y => (hVlim y).mul (hlim y)
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.CutoffCost
section
open TfcTf000 MeasureTheory Filter Topology Set
namespace CriticalScale
theorem cutoff_cost {N : ℕ} {b : Profile N} (hm : AEStronglyMeasurable b (lebesgue N))
    {r : ℝ} (hr : 0<r) (hi : Integrable (absPow r b) (lebesgue N)) :
    Tendsto (fun n => localLq r (ballCut n b)) atTop (𝓝 (localLq r b)) := by
  apply tendsto_integral_filter_of_dominated_convergence (absPow r b)
  · exact Eventually.of_forall fun n => ((hm.indicator measurableSet_ball).aemeasurable.abs.pow_const r).aestronglyMeasurable
  · apply Eventually.of_forall
    intro n
    apply ae_of_all
    intro x
    change ‖|(ballCut n b) x|^r‖≤|b x|^r
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases h : x∈Metric.ball (0:Space N) (n:ℝ)
    · simp [ballCut,indicator_of_mem h]
    · simp only [ballCut,indicator_of_notMem h,abs_zero,Real.zero_rpow hr.ne']
      exact Real.rpow_nonneg (abs_nonneg _) _
  · exact hi
  · exact ae_of_all _ fun x => tendsto_const_nhds.congr' ((ballCut_eventually b x).mono fun n h => congrArg (fun z : ℝ => |z|^r) h.symm)
theorem cutoff_mem_two {N : ℕ} {b : Profile N} (hm : AEStronglyMeasurable b (lebesgue N))
    (hb : ∀ x, |b x|≤1) (n : ℕ) : MemLp (ballCut n b) 2 (lebesgue N) := by
  let S := Metric.ball (0:Space N) (n:ℝ)
  have H : MemLp (S.indicator (fun _ : Space N => (1:ℝ))) 2 (volume : Measure (Space N)) :=
    memLp_indicator_const _ measurableSet_ball.nullMeasurableSet _ (Or.inr measure_ball_lt_top.ne)
  apply H.mono' (hm.indicator measurableSet_ball) (ae_of_all _ fun x => ?_)
  by_cases h : x∈S
  · simpa [ballCut,S,show x∈Metric.ball 0 (n:ℝ) from h,Real.norm_eq_abs] using hb x
  · simp [ballCut,S,show x∉Metric.ball 0 (n:ℝ) from h]
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.CriticalEnergyCeiling
section
open TfcTf000 MeasureTheory Filter Topology HardCap
namespace CriticalScale
theorem energy_ceiling {N : ℕ} {α p r : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N) (hp : 0<p) (hr2 : 2<r)
    (hr : r=2*N*p/((N:ℝ)+α)) {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ n, r<q n)
    {u : ℕ → Profile N} (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (u n))
    {e : ℝ} (he : Tendsto (fun n => energy ⟨N,α,p,q n⟩ (u n)) atTop (𝓝 e))
    {b : Profile N} (hm : AEStronglyMeasurable b (lebesgue N)) (hb : ∀ x, |b x|≤1)
    (hI : Integrable (absPow r b) (lebesgue N)) (hJ : 0<localLq r b)
    (hrow : ∀ x, Integrable (fun y => rieszKernel N α (x-y)*absPow p b y) (lebesgue N))
    (hbal : ∀ x, potential ⟨N,α,p,0⟩ b x*absPow p b x=absPow r b x) :
    e≤α/(2*N*p)*localLq r b := by
  let J := localLq r b
  let B := fun n => localLq r (ballCut n b)
  let D := fun n => interaction ⟨N,α,p,0⟩ (ballCut n b)
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr0 : 0<r := by linarith
  have hBB : Tendsto B atTop (𝓝 J) := cutoff_cost hm hr0 hI
  have hDD : Tendsto D atTop (𝓝 J) := by
    have heq := funext hbal
    have h := cutoff_interaction ha han hp b hm hrow (heq ▸ hI)
    change Tendsto D atTop (𝓝 (∫ x, potential ⟨N,α,p,0⟩ b x*absPow p b x ∂lebesgue N)) at h
    rwa [heq] at h
  have hX : 2*p*N*(J/r)/(((N:ℝ)+α)*J)=1 := by
    have : J≠0 := hJ.ne'
    rw [hr]; field_simp <;> ring
  have hratio : Tendsto (fun n => Restoration.restoringRatio N α p (B n/r) (D n)) atTop (𝓝 1) := by
    rw [←hX]
    exact ((hBB.div_const r).const_mul _).div (hDD.const_mul _) (mul_pos (add_pos hn0 ha) hJ).ne'
  have hcost := ((hBB.div_const r).const_mul (α/((N:ℝ)+α))).mul (hratio.rpow_const (p:=(N:ℝ)/α) (Or.inl one_ne_zero))
  have he0 : e≤α/((N:ℝ)+α)*(J/r)*(1:ℝ)^((N:ℝ)/α) := by
    apply ge_of_tendsto hcost
    filter_upwards [hBB.eventually (lt_mem_nhds hJ),hDD.eventually (lt_mem_nhds hJ)] with n hnB hnD
    have hcap x : |ballCut n b x|≤1 := by
      by_cases h : x∈Metric.ball (0:Space N) (n:ℝ)
      · simpa [ballCut,h] using hb x
      · simp [ballCut,h]
    have hnz : NonzeroAE (ballCut n b) := by
      intro hh
      have hz : absPow r (ballCut n b) =ᵐ[lebesgue N] 0 := hh.mono fun x hx => by
        change |ballCut n b x|^r=0
        change ballCut n b x=0 at hx
        simp [hx,hr0.ne']
      have hzero := integral_congr_ae hz
      change 0<∫ x, absPow r (ballCut n b) x ∂lebesgue N at hnB
      simpa [hzero] using hnB
    exact trial_comparison hn ha hp hr2 hr hq hqr hg he _ (cutoff_mem_two hm hb n) (ae_of_all _ hcap) hnz hnB hnD
  rw [Real.one_rpow,mul_one,hr] at he0
  convert he0 using 1
  field_simp <;> ring
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.GroundLimitCost
section
open TfcTf000 MeasureTheory Filter Topology Set HardCap
namespace CriticalScale
theorem ground_limit_cost {N : ℕ} {α p r : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N) (hp : 0<p) (hr2 : 2<r)
    (hr : r=2*N*p/((N:ℝ)+α)) {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ n, r<q n)
    {u : ℕ → Profile N} (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (u n))
    {e : ℝ} (he : Tendsto (fun n => energy ⟨N,α,p,q n⟩ (u n)) atTop (𝓝 e))
    {W b : Profile N} (hc : Continuous b) (hb : ∀ x, 0<b x ∧ b x≤1)
    (hI : Integrable (absPow r b) (lebesgue N))
    (hrow : ∀ x, Integrable (fun y => rieszKernel N α (x-y)*absPow p b y) (lebesgue N))
    (hE : ∀ x, W x=potential ⟨N,α,p,0⟩ b x) (hP : ∀ x, W x=b x^(r-p)) :
    e≤α/(2*N*p)*localLq r b := by
  refine energy_ceiling hn ha han hp hr2 hr hq hqr hg he hc.aestronglyMeasurable
    (fun x => by simpa only [abs_of_pos (hb x).1] using (hb x).2) hI ?_ hrow ?_
  · letI : (ae (lebesgue N)).NeBot := by unfold lebesgue; infer_instance
    have hpos x : 0<absPow r b x := Real.rpow_pos_of_pos (abs_pos.mpr (hb x).1.ne') _
    refine lt_of_le_of_ne (localLq_nonneg _ _) ?_
    intro h
    have hh := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => (hpos x).le) hI).mp h.symm
    obtain ⟨x,hx⟩ := hh.exists
    exact (hpos x).ne' hx
  · intro x
    rw [←hE,hP]
    change b x^(r-p)*|b x|^p=|b x|^r
    rw [abs_of_pos (hb x).1,←Real.rpow_add (hb x).1,sub_add_cancel]
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.CriticalRowPassage
section
open TfcTf000 HardCap SmallSetInteraction MeasureTheory Filter Set Topology
namespace CriticalScale
theorem critical_row_passage {N : ℕ} (hn : 1≤N) {α p r : ℝ} (ha : 0<α) (han : α<N)
    (hp : 0<p) (hr : r=2*N*p/((N:ℝ)+α)) {w : ℕ → Profile N} {b : Profile N}
    (hw : ∀ n y, 0≤w n y ∧ w n y≤1)
    (hmono : ∀ n {x y}, ‖x‖≤‖y‖ → w n y≤w n x)
    (hi : ∀ n, Integrable (absPow p (w n)) (lebesgue N))
    {B : ℝ} (hB : ∀ᶠ n in atTop, localLq r (w n)≤B)
    (hpoint : ∀ y, Tendsto (fun n => w n y) atTop (𝓝 (b y))) (x : Space N) :
    Tendsto (fun n => densityPotential N α (absPow p (w n)) x) atTop
      (𝓝 (densityPotential N α (absPow p b) x)) := by
  let t := 2*(N:ℝ)/((N:ℝ)+α)
  let d := ((N:ℝ)+α)/2
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have ht : 1<t := by dsimp [t]; rw [lt_div_iff₀ (add_pos hn0 ha)]; linarith
  have ht0 := zero_lt_one.trans ht
  have hpt : p*t=r := by rw [hr]; dsimp [t]; ring
  have hdt : (N:ℝ)/t=d := by dsimp [t,d]; field_simp <;> ring
  let f := fun n => absPow p (w n)
  have hnns n y : 0≤f n y := Real.rpow_nonneg (abs_nonneg _) _
  have hcap n y : f n y≤1 := by
    change |w n y|^p≤1
    rw [abs_of_nonneg (hw n y).1]
    exact Real.rpow_le_one (hw n y).1 (hw n y).2 hp.le
  have hm n {x y : Space N} (h : ‖x‖≤‖y‖) : f n y≤f n x := by
    change |w n y|^p≤|w n x|^p
    rw [abs_of_nonneg (hw n y).1,abs_of_nonneg (hw n x).1]
    exact Real.rpow_le_rpow (hw n y).1 (hmono n h) hp.le
  let C := max 0 ((B/AlphaZero.unitVolume N)^t⁻¹)
  apply density_row_limit hn ha han (d:=d) (by dsimp [d]; linarith) (by dsimp [d]; linarith) (le_max_left 0 _ : 0≤C)
    (fun n => (hi n).aestronglyMeasurable) (fun n y => ⟨hnns n y,hcap n y⟩)
  · filter_upwards [hB] with n hnB
    have hI : Integrable (absPow t (f n)) (lebesgue N) := by
      apply (hi n).mono' ((hi n).aestronglyMeasurable.aemeasurable.abs.pow_const t).aestronglyMeasurable
      apply ae_of_all
      intro y
      change ‖|f n y|^t‖≤f n y
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),abs_of_nonneg (hnns _ _)]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (hnns n y) (hcap n y) zero_le_one ht.le
    have heq : absPow t (f n)=absPow r (w n) := by
      funext y
      change |f n y|^t=|w n y|^r
      rw [abs_of_nonneg (hnns n y)]
      change (|w n y|^p)^t=_
      rw [←Real.rpow_mul (abs_nonneg _),hpt]
    have hB' : localLq t (f n)≤B := by simpa only [localLq,heq] using (show (∫ y, absPow r (w n) y ∂lebesgue N)≤B from hnB)
    intro y hy
    have H := radial_moment_bound ht0 (hnns n) (fun h => hm n h) hI hB' hy
    rw [hdt] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  · intro y
    exact (hpoint y).abs.rpow_const (Or.inr hp.le)
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.LimitMoment
section
open MeasureTheory Filter TfcTf000 Topology
namespace CriticalScale
theorem limit_moment {N : ℕ} {r p B : ℝ} (hp : 0<p) (hpr : p≤r)
    {w : ℕ → Profile N} {b : Profile N} (hb : Continuous b)
    (hw : ∀ n x, 0≤w n x ∧ w n x≤1)
    (hi : ∀ n, Integrable (absPow p (w n)) (lebesgue N))
    (hB : ∀ᶠ n in atTop, localLq r (w n)≤B)
    (hl : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (b x))) :
    Integrable (absPow r b) (lebesgue N) ∧ localLq r b≤B := by
  let f := fun n => absPow r (w n)
  have hr := hp.trans_le hpr
  have hmeas n : AEStronglyMeasurable (f n) (lebesgue N) := by
    have hm := ((hi n).aestronglyMeasurable.aemeasurable.pow_const (r/p)).aestronglyMeasurable
    apply hm.congr (ae_of_all _ fun x => ?_)
    change (|w n x|^p)^(r/p)=|w n x|^r
    rw [←Real.rpow_mul (abs_nonneg _),show p*(r/p)=r by field_simp]
  have hI n : Integrable (f n) (lebesgue N) := by
    apply (hi n).mono' (hmeas n)
    apply ae_of_all
    intro x
    change ‖|w n x|^r‖≤|w n x|^p
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),abs_of_nonneg (hw n x).1]
    exact Real.rpow_le_rpow_of_exponent_ge' (hw n x).1 (hw n x).2 hp.le hpr
  have hbf : AEStronglyMeasurable (absPow r b) (lebesgue N) :=
    (hb.abs.rpow_const fun _ => Or.inr hr.le).aestronglyMeasurable
  have hlim : eLpNorm (absPow r b) 1 (lebesgue N)≤ENNReal.ofReal B := by
    apply Lp.eLpNorm_le_of_ae_tendsto (f:=f) _ hmeas hbf (ae_of_all _ fun x => (hl x).abs.rpow_const (Or.inr hr.le))
    filter_upwards [hB] with n hn
    rw [eLpNorm_one_eq_lintegral_eNorm (hmeas n),←ofReal_integral_norm_eq_lintegral_eNorm (hI n)]
    apply ENNReal.ofReal_le_ofReal
    have hpos x : 0≤f n x := Real.rpow_nonneg (abs_nonneg _) _
    simpa only [localLq,f,Real.norm_of_nonneg (hpos _)] using hn
  have hbi : Integrable (absPow r b) (lebesgue N) := memLp_one_iff_integrable.mp (hlim.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hbi,?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm hbf,←ofReal_integral_norm_eq_lintegral_eNorm hbi] at hlim
  have hB0 : 0≤B := by obtain ⟨n,hn⟩ := hB.exists; exact (localLq_nonneg r (w n)).trans hn
  have hval := (ENNReal.ofReal_le_ofReal_iff hB0).mp hlim
  have hpos x : 0≤absPow r b x := Real.rpow_nonneg (abs_nonneg _) _
  simpa only [localLq,Real.norm_of_nonneg (hpos _)] using hval
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.FrozenProfileCompact
section
open TfcTf000 SmallSetInteraction PotentialRegularity MeasureTheory Filter Set HardCap
open scoped Topology
namespace CriticalScale
set_option maxHeartbeats 800000 in
theorem frozen_profile_compact {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 2<p) {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hq : Tendsto q atTop (𝓝 (2*N*p/((N:ℝ)+α)))) (hqr : ∀ j, 2*N*p/((N:ℝ)+α)<q j)
    (hg : ∀ j, frozenGround N α p (q j) (u j)) :
    let M := fun j => essSup (u j) (lebesgue N)
    let l := fun j => (M j)^((q j-2*p)/α)
    ∃ (z : ℕ → Space N) (v : ℕ → Profile N) (R : ℕ → ℝ),
      (∀ j, (v j =ᵐ[lebesgue N] fun x => u j (x+z j)) ∧
      (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, v j x=f ‖x‖) ∧ v j 0=M j ∧
      0<R j ∧ (∀ x, ‖x‖<R j → 0<v j x) ∧ (∀ x, R j≤‖x‖ → v j x=0)) ∧
      Tendsto M atTop atTop ∧ Tendsto l atTop (𝓝 0) ∧
      Tendsto (fun j => (M j)^(2-q j)) atTop (𝓝 0) ∧ Tendsto (fun j => R j/l j) atTop atTop ∧
      ∃ (W : C(Space N,ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧ W 0=1 ∧
        TendstoLocallyUniformly (fun n => densityPotential N α
          (absPow p (fun x => v (φ n) (l (φ n) • x)/M (φ n)))) W atTop ∧
        TendstoLocallyUniformly (fun n x => v (φ n) (l (φ n) • x)/M (φ n))
          (fun x => (W x)^((2*N*p/((N:ℝ)+α)-p)⁻¹)) atTop := by
  intro M l
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have haN := han.trans_le (min_le_right _ _)
  have hratio := (div_lt_one hn0).mpr haN
  let a := fun j => (⟨N,α,p,q j⟩ : Parameters)
  have hg' j : IsGroundState (a j) (u j) := from_frozen_one hn ha han (by linarith) (hqr j) (hg j)
  choose z v R ht hr hc hR hpos htail hgs hM' hbd hfloor using fun j => centered_ball_floor (hg' j) hp
  obtain ⟨hMt,hlt,hμ⟩ := frozen_three_limits hn ha han hp hq hqr hg
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hMt.eventually_ge_atTop 1)
  let k (n : ℕ) := J+n
  have hk (n : ℕ) : 1≤essSup (v (k n)) (lebesgue N) := by
    rw [hM' (k n)]
    exact hJ _ (Nat.le_add_right _ _)
  obtain ⟨W,ψ,hψ,hW⟩ := ground_field_compact hn ha haN hp rfl (fun n => q (k n)) (fun n => v (k n))
    (fun n => hqr (k n)) (fun n => hgs (k n)) (fun n => ⟨_,hR (k n),htail (k n)⟩) hk
  have hM j : 0<M j := (peak_ae_bound (hg' j)).2
  have hl j : 0<l j := Real.rpow_pos_of_pos (hM j) _
  let w := fun j (x : Space N) => v j (l j • x)/M j
  have hRad : Tendsto (fun j => R j/l j) atTop atTop := by
    let ρ := fun j => absPow p (w j)
    have hcap j : ∀ᵐ x ∂lebesgue N, v j x≤M j := by
      rw [show M j=essSup (v j) (lebesgue N) from (hM' j).symm]
      exact (peak_ae_bound (hgs j)).1
    have hdata j := density_inputs (a:=a j) (hgs j) (hR j) (htail j) (hl j) (hcap j) (hM j)
    have hpeak j : ∃ x, 1/2≤potential (a j) (w j) x := by
      have H := peak_field_floor (a:=a j) (hgs j)
      dsimp only at H
      rw [hM' j] at H; exact H
    letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
    choose y hy using fun j => exists_norm_eq (Space N) (hR j).le
    let x := fun j => (l j)⁻¹ • y j
    have hx j : ‖x j‖=R j/l j := by
      simp only [x,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hl j)).le,hy,div_eq_mul_inv,mul_comm]
    apply radius_diverges_of_edge hn ha haN (ρ:=ρ) (fun j => (hdata j).1) (fun j => (hdata j).2.1)
      hpeak (fun j => ae_of_all _ (hdata j).2.2) hx
    have hpr : p<2*N*p/((N:ℝ)+α) := by
      rw [lt_div_iff₀ (add_pos hn0 ha)]
      nlinarith [mul_pos (by linarith : 0<p) (sub_pos.mpr haN)]
    apply (edge_field_tends_zero hp hpr hq hMt).congr'
    refine Eventually.of_forall fun j => ?_
    change _=potential (a j) (w j) (x j)
    rw [show potential (a j) (w j) (x j)=(M j)^(p-q j)*potential (a j) (v j) (l j • x j) from
      peak_scale_field (a j) (v j) (hM j) ha (x j)]
    have hxy : l j • x j=y j := by dsimp only [x]; rw [smul_smul,mul_inv_cancel₀ (hl j).ne',one_smul]
    rw [hxy,hbd j (y j) (hy j)]
  let V := fun n => densityPotential N α (scaledSource α p (q (k n)) (v (k n)))
  have hvcont (n : ℕ) : Continuous (V n) := continuous_iff_continuousAt.mpr fun x₀ => by
    apply Metric.continuousAt_iff.mpr
    intro ε he
    obtain ⟨d,hd,h⟩ := ground_field_rows hn ha haN hp rfl (fun n => q (k n)) (fun n => v (k n))
      (fun n => hqr (k n)) (fun n => hgs (k n)) (fun n => ⟨_,hR (k n),htail (k n)⟩) hk x₀ he
    exact ⟨d,hd,fun x hx => h x hx n⟩
  refine ⟨z,v,R,fun j => ⟨ht j,hr j,hc j,hR j,hpos j,htail j⟩,hMt,hlt,hμ,hRad,W,k ∘ ψ,
    (show StrictMono k from fun a b h => Nat.add_lt_add_left h J).comp hψ,?_,?_,?_⟩
  · have hv0 (n : ℕ) : V n 0=(M (k n))^(2-q (k n))+1 := by
      have h0 : v (k n) 0=essSup (v (k n)) (lebesgue N) := (hc (k n)).trans (hM' (k n)).symm
      have hh := center_field_value (hgs (k n)) h0 (hr (k n)) (hvcont n).continuousAt
      change V n 0=(essSup (v (k n)) (lebesgue N))^(2-q (k n))+1 at hh
      rw [hM' (k n)] at hh
      exact hh
    have hpoint : Tendsto (fun n => V (ψ n) 0) atTop (𝓝 (W 0)) :=
      hW.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (0 : Space N))
    have hφ : StrictMono (k ∘ ψ) := (show StrictMono k from fun a b h => Nat.add_lt_add_left h J).comp hψ
    have hlim : Tendsto (fun n => V (ψ n) 0) atTop (𝓝 (0+1 : ℝ)) := by
      simp_rw [hv0]
      exact (hμ.comp hφ.tendsto_atTop).add_const 1
    simpa only [zero_add] using tendsto_nhds_unique hpoint hlim
  · have heq (j : ℕ) : essSup (v j) (lebesgue N)=essSup (u j) (lebesgue N) := hM' j
    simpa only [Function.comp_def,scaledSource,heq,hM',M,l] using hW
  · let φ := k ∘ ψ
    have hφ : StrictMono φ := (show StrictMono k from fun a b h => Nat.add_lt_add_left h J).comp hψ
    let r := 2*N*p/((N:ℝ)+α)
    have hpr : p<r := by
      dsimp [r]; rw [lt_div_iff₀ (add_pos hn0 ha)]
      nlinarith [mul_pos (by linarith : 0<p) (sub_pos.mpr haN)]
    have hnon j x : 0≤w j x := by
      apply div_nonneg _ (hM j).le
      by_cases h : ‖l j • x‖<R j
      · exact (hpos j _ h).le
      · rw [htail j _ (le_of_not_gt h)]
    have hcmp n : ∀ x, ‖x‖<R (φ n)/l (φ n) → (w (φ n) x)^(q (φ n)-p)≤V (ψ n) x ∧
        V (ψ n) x≤(w (φ n) x)^(q (φ n)-p)+interiorError (M (φ n)) p (q (φ n)) := by
      let j := φ n
      have h0 : v j 0=essSup (v j) (lebesgue N) := (hc j).trans (hM' j).symm
      have h := interior_error (hgs j) hp (hR j) h0 (hr j) (hpos j) (htail j) (hfloor j) (hvcont (ψ n))
      have hEq : V (ψ n)=potential (a j) (w j) := by
        change densityPotential N α (scaledSource α p (q j) (v j))=_
        unfold scaledSource
        rw [hM' j]; rfl
      rw [hEq]
      dsimp only at h
      rw [hM' j] at h
      exact h
    exact recover_profile W.continuous hW (fun n => hnon (φ n)) ((hq.sub_const p).comp hφ.tendsto_atTop)
      (sub_pos.mpr hpr) (fun n => sub_pos.mpr (hpr.trans (hqr (φ n)))) (hRad.comp hφ.tendsto_atTop)
      ((error_tendsto hp hpr hq hMt).comp hφ.tendsto_atTop) hcmp
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.FixedEnergyCeiling
section
open TfcTf000 SmallSetInteraction PotentialRegularity MeasureTheory Filter Set HardCap
open scoped Topology
namespace CriticalScale
set_option maxHeartbeats 800000 in
theorem fixed_energy_ceiling {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 2<p) {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hq : Tendsto q atTop (𝓝 (2*N*p/((N:ℝ)+α)))) (hqr : ∀ j, 2*N*p/((N:ℝ)+α)<q j)
    (hg : ∀ j, frozenGround N α p (q j) (u j)) (z : ℕ → Space N) (v : ℕ → Profile N) (R : ℕ → ℝ)
    (hwit : ∀ j, CenteredWitness ⟨N,α,p,q j⟩ (u j) (z j) (v j) (R j)) :
    let M := fun j => essSup (u j) (lebesgue N)
    let l := fun j => (M j)^((q j-2*p)/α);
      (∀ j, (v j =ᵐ[lebesgue N] fun x => u j (x+z j)) ∧
      (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, v j x=f ‖x‖) ∧ v j 0=M j ∧
      0<R j ∧ (∀ x, ‖x‖<R j → 0<v j x) ∧ (∀ x, R j≤‖x‖ → v j x=0)) ∧
      Tendsto M atTop atTop ∧ Tendsto l atTop (𝓝 0) ∧
      Tendsto (fun j => (M j)^(2-q j)) atTop (𝓝 0) ∧ Tendsto (fun j => R j/l j) atTop atTop ∧
      ∃ (W : C(Space N,ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧ W 0=1 ∧
        TendstoLocallyUniformly (fun n => densityPotential N α
          (absPow p (fun x => v (φ n) (l (φ n) • x)/M (φ n)))) W atTop ∧
        TendstoLocallyUniformly (fun n x => v (φ n) (l (φ n) • x)/M (φ n))
          (fun x => (W x)^((2*N*p/((N:ℝ)+α)-p)⁻¹)) atTop ∧
        (∀ x, 0<W x) ∧
        Integrable (fun y => (W y)^(2*N/((N:ℝ)-α))) (lebesgue N) ∧
        (∀ x, W x=densityPotential N α (fun y => (W y)^(((N:ℝ)+α)/((N:ℝ)-α))) x) ∧
        (∀ (σ : ℕ → ℕ) (e : ℝ), StrictMono σ →
          Tendsto (fun n => energy ⟨N,α,p,q (σ n)⟩ (u (σ n))) atTop (𝓝 e) →
          e≤α/(2*N*p)*localLq (2*N*p/((N:ℝ)+α)) (fun x => (W x)^((2*N*p/((N:ℝ)+α)-p)⁻¹))) := by
  intro M l
  obtain ⟨hv,hMt,hlt,hμ,hRad,W,φ,hφ,h0,hV,hw⟩ := fixed_profile_compact hn ha han hp hq hqr hg z v R hwit
  refine ⟨hv,hMt,hlt,hμ,hRad,W,φ,hφ,h0,hV,hw,?_⟩
  let a := fun j => (⟨N,α,p,q j⟩ : Parameters)
  let r := 2*N*p/((N:ℝ)+α)
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have haN := han.trans_le (min_le_right _ _)
  have hs := add_pos hn0 ha
  have hpr : p<r := by dsimp [r]; rw [lt_div_iff₀ hs]; nlinarith [mul_pos (by linarith : 0<p) (sub_pos.mpr haN)]
  have hgs j : IsGroundState (a j) (u j) := from_frozen_one hn ha han (by linarith [(div_lt_one hn0).mpr haN]) (hqr j) (hg j)
  have hvgs j : IsGroundState (a j) (v j) := by
    apply (isGroundState_congr_ae (params:=a j) (u:=v j) (v:=TfcTf000.translate (-(z j)) (u j)) ?_).2 ((isGroundState_translate_iff (a j) (-(z j)) (u j)).2 (hgs j))
    change v j =ᵐ[lebesgue N] fun x => u j (x - -(z j))
    simpa only [sub_neg_eq_add] using (hv j).1
  let w := fun n x => v (φ n) (l (φ n) • x)/M (φ n)
  let b := fun x => (W x)^((r-p)⁻¹)
  have hM j : 0<M j := (peak_ae_bound (hgs j)).2
  have hl j : 0<l j := Real.rpow_pos_of_pos (hM j) _
  have hm j {x y : Space N} (h : ‖x‖≤‖y‖) : v j y≤v j x := by
    obtain ⟨f,hf,he⟩ := (hv j).2.1
    rw [he y,he x]; exact hf (norm_nonneg _) (norm_nonneg _) h
  have hcap j x : v j x≤M j := (hm j (x:=0) (by simp)).trans (hv j).2.2.1.le
  have hnn j x : 0≤v j x := by
    obtain ⟨_,_,_,_,hi,ho⟩ := hv j
    by_cases h : ‖x‖<R j
    · exact (hi x h).le
    · rw [ho x (le_of_not_gt h)]
  have H n : Integrable (absPow p (w n)) (lebesgue N) :=
    (density_inputs (hvgs (φ n)) (hv (φ n)).2.2.2.1 (hv (φ n)).2.2.2.2.2 (hl (φ n)) (ae_of_all _ (hcap _)) (hM (φ n))).1
  have hwl x : Tendsto (fun n => w n x) atTop (𝓝 (b x)) :=
    hw.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  have hvl x : Tendsto (fun n => densityPotential N α (absPow p (w n)) x) atTop (𝓝 (W x)) :=
    hV.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  have hnW x : 0≤W x := ge_of_tendsto (hvl x) (Eventually.of_forall fun n => integral_nonneg fun y =>
    mul_nonneg (rieszKernel_nonneg ha haN (x-y)) (Real.rpow_nonneg (abs_nonneg (w n y)) p))
  have hB : ∀ᶠ n in atTop, localLq r (w n) ≤ momentBound N α p := by
    filter_upwards [(hMt.comp hφ.tendsto_atTop).eventually_ge_atTop 1] with n h
    exact critical_moment_bound hn ha rfl (hp.trans hpr) (hqr (φ n)) hp (hvgs (φ n)) h
  have hbw n y : 0≤w n y ∧ w n y≤1 :=
    ⟨div_nonneg (hnn _ _) (hM _).le,(div_le_one (hM _)).2 (hcap _ _)⟩
  have hmw n {x y : Space N} (hy : ‖x‖≤‖y‖) : w n y≤w n x := by
    apply div_le_div_of_nonneg_right _ (hM _).le
    apply hm
    simpa only [norm_smul] using mul_le_mul_of_nonneg_left hy (norm_nonneg (l (φ n)))
  have hE : (r-p)⁻¹*p=((N:ℝ)+α)/((N:ℝ)-α) := by
    have he : r-p=p*((N:ℝ)-α)/((N:ℝ)+α) := by dsimp [r]; field_simp <;> ring
    rw [he]; field_simp [sub_ne_zero.mpr haN.ne',show p≠0 by linarith] <;> ring
  have heq : absPow p b=fun y => (W y)^(((N:ℝ)+α)/((N:ℝ)-α)) := by
    funext y
    change |(W y)^((r-p)⁻¹)|^p=_
    rw [abs_of_nonneg (Real.rpow_nonneg (hnW y) _),←Real.rpow_mul (hnW y),hE]
  have hbc : Continuous b := W.continuous.rpow_const fun _ => Or.inr (inv_nonneg.mpr (sub_pos.mpr hpr).le)
  have hbi := limit_moment (by linarith : 0<p) hpr.le hbc hbw H hB hwl
  have hEr : (r-p)⁻¹*r=2*N/((N:ℝ)-α) := by
    have hplus : (r-p)⁻¹*r=1+(r-p)⁻¹*p := by
      have he := inv_mul_cancel₀ (sub_pos.mpr hpr).ne'
      linear_combination he
    rw [hplus,hE]; field_simp [sub_ne_zero.mpr haN.ne']; ring
  have hcrit : absPow r b=fun y => (W y)^(2*N/((N:ℝ)-α)) := by
    funext y
    change |(W y)^((r-p)⁻¹)|^r=_
    rw [abs_of_nonneg (Real.rpow_nonneg (hnW y) _),←Real.rpow_mul (hnW y),hEr]
  have hrow x := critical_row_passage hn ha haN (by linarith : 0<p) (r:=r) rfl hbw (fun n _ _ h => hmw n h) H hB hwl x
  have hInt x := critical_row_integrable hn ha haN (by linarith : 0<p) (r:=r) rfl hbw (fun n _ _ h => hmw n h) H hB hwl x
  have heqn x := tendsto_nhds_unique (hvl x) (hrow x)
  have hstrict (x : Space N) : 0<W x := by
    apply lt_of_le_of_ne (hnW x)
    intro hx
    have hz : densityPotential N α (absPow p b) x=0 := (heqn x).symm.trans hx.symm
    have hnn' y : 0≤rieszKernel N α (x-y)*absPow p b y :=
      mul_nonneg (rieszKernel_nonneg ha haN _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hzero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn') (hInt x)).1 hz
    letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
    have hne : ∀ᵐ y ∂lebesgue N, y≠x := volume.ae_ne x
    have hbad : b =ᵐ[(volume : Measure (Space N))] fun _ => 0 := by
      filter_upwards [hzero,hne] with y hy hxy
      by_contra hny
      exact (mul_pos (rieszKernel_pos_of_ne_zero ha haN (sub_ne_zero.mpr hxy.symm))
        (Real.rpow_pos_of_pos (abs_pos.mpr hny) p)).ne' hy
    have hc := congrFun (Measure.eq_of_ae_eq hbad hbc continuous_const) 0
    simpa [b,h0] using hc
  refine ⟨hstrict,hcrit ▸ hbi.1,fun x => heq ▸ heqn x,?_⟩
  intro σ e hσ he
  have hb' x : 0<b x ∧ b x≤1 := ⟨Real.rpow_pos_of_pos (hstrict x) _,le_of_tendsto (hwl x) (Eventually.of_forall fun n => (hbw n x).2)⟩
  have hP x : W x=b x^(r-p) := (Real.rpow_inv_rpow (hnW x) (sub_pos.mpr hpr).ne').symm
  exact ground_limit_cost hn ha haN (by linarith : 0<p) (hp.trans hpr) rfl (hq.comp hσ.tendsto_atTop)
    (fun n => hqr (σ n)) (fun n => hgs (σ n)) he hbc hb' hbi.1 hInt heqn hP
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.FrozenEnergyCeiling
section
open TfcTf000 SmallSetInteraction PotentialRegularity MeasureTheory Filter Set HardCap
open scoped Topology
namespace CriticalScale
set_option maxHeartbeats 800000 in
theorem frozen_energy_ceiling {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 2<p) {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hq : Tendsto q atTop (𝓝 (2*N*p/((N:ℝ)+α)))) (hqr : ∀ j, 2*N*p/((N:ℝ)+α)<q j)
    (hg : ∀ j, frozenGround N α p (q j) (u j)) :
    let M := fun j => essSup (u j) (lebesgue N)
    let l := fun j => (M j)^((q j-2*p)/α)
    ∃ (z : ℕ → Space N) (v : ℕ → Profile N) (R : ℕ → ℝ),
      (∀ j, (v j =ᵐ[lebesgue N] fun x => u j (x+z j)) ∧
      (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, v j x=f ‖x‖) ∧ v j 0=M j ∧
      0<R j ∧ (∀ x, ‖x‖<R j → 0<v j x) ∧ (∀ x, R j≤‖x‖ → v j x=0)) ∧
      Tendsto M atTop atTop ∧ Tendsto l atTop (𝓝 0) ∧
      Tendsto (fun j => (M j)^(2-q j)) atTop (𝓝 0) ∧ Tendsto (fun j => R j/l j) atTop atTop ∧
      ∃ (W : C(Space N,ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧ W 0=1 ∧
        TendstoLocallyUniformly (fun n => densityPotential N α
          (absPow p (fun x => v (φ n) (l (φ n) • x)/M (φ n)))) W atTop ∧
        TendstoLocallyUniformly (fun n x => v (φ n) (l (φ n) • x)/M (φ n))
          (fun x => (W x)^((2*N*p/((N:ℝ)+α)-p)⁻¹)) atTop ∧
        (∀ x, 0<W x) ∧
        Integrable (fun y => (W y)^(2*N/((N:ℝ)-α))) (lebesgue N) ∧
        (∀ x, W x=densityPotential N α (fun y => (W y)^(((N:ℝ)+α)/((N:ℝ)-α))) x) ∧
        (∀ (σ : ℕ → ℕ) (e : ℝ), StrictMono σ →
          Tendsto (fun n => energy ⟨N,α,p,q (σ n)⟩ (u (σ n))) atTop (𝓝 e) →
          e≤α/(2*N*p)*localLq (2*N*p/((N:ℝ)+α)) (fun x => (W x)^((2*N*p/((N:ℝ)+α)-p)⁻¹))) := by
  intro M l
  obtain ⟨z,v,R,hv,hMt,hlt,hμ,hRad,W,φ,hφ,h0,hV,hw⟩ := frozen_profile_compact hn ha han hp hq hqr hg
  refine ⟨z,v,R,hv,hMt,hlt,hμ,hRad,W,φ,hφ,h0,hV,hw,?_⟩
  let a := fun j => (⟨N,α,p,q j⟩ : Parameters)
  let r := 2*N*p/((N:ℝ)+α)
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have haN := han.trans_le (min_le_right _ _)
  have hs := add_pos hn0 ha
  have hpr : p<r := by dsimp [r]; rw [lt_div_iff₀ hs]; nlinarith [mul_pos (by linarith : 0<p) (sub_pos.mpr haN)]
  have hgs j : IsGroundState (a j) (u j) := from_frozen_one hn ha han (by linarith [(div_lt_one hn0).mpr haN]) (hqr j) (hg j)
  have hvgs j : IsGroundState (a j) (v j) := by
    apply (isGroundState_congr_ae (params:=a j) (u:=v j) (v:=TfcTf000.translate (-(z j)) (u j)) ?_).2 ((isGroundState_translate_iff (a j) (-(z j)) (u j)).2 (hgs j))
    change v j =ᵐ[lebesgue N] fun x => u j (x - -(z j))
    simpa only [sub_neg_eq_add] using (hv j).1
  let w := fun n x => v (φ n) (l (φ n) • x)/M (φ n)
  let b := fun x => (W x)^((r-p)⁻¹)
  have hM j : 0<M j := (peak_ae_bound (hgs j)).2
  have hl j : 0<l j := Real.rpow_pos_of_pos (hM j) _
  have hm j {x y : Space N} (h : ‖x‖≤‖y‖) : v j y≤v j x := by
    obtain ⟨f,hf,he⟩ := (hv j).2.1
    rw [he y,he x]; exact hf (norm_nonneg _) (norm_nonneg _) h
  have hcap j x : v j x≤M j := (hm j (x:=0) (by simp)).trans (hv j).2.2.1.le
  have hnn j x : 0≤v j x := by
    obtain ⟨_,_,_,_,hi,ho⟩ := hv j
    by_cases h : ‖x‖<R j
    · exact (hi x h).le
    · rw [ho x (le_of_not_gt h)]
  have H n : Integrable (absPow p (w n)) (lebesgue N) :=
    (density_inputs (hvgs (φ n)) (hv (φ n)).2.2.2.1 (hv (φ n)).2.2.2.2.2 (hl (φ n)) (ae_of_all _ (hcap _)) (hM (φ n))).1
  have hwl x : Tendsto (fun n => w n x) atTop (𝓝 (b x)) :=
    hw.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  have hvl x : Tendsto (fun n => densityPotential N α (absPow p (w n)) x) atTop (𝓝 (W x)) :=
    hV.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  have hnW x : 0≤W x := ge_of_tendsto (hvl x) (Eventually.of_forall fun n => integral_nonneg fun y =>
    mul_nonneg (rieszKernel_nonneg ha haN (x-y)) (Real.rpow_nonneg (abs_nonneg (w n y)) p))
  have hB : ∀ᶠ n in atTop, localLq r (w n) ≤ momentBound N α p := by
    filter_upwards [(hMt.comp hφ.tendsto_atTop).eventually_ge_atTop 1] with n h
    exact critical_moment_bound hn ha rfl (hp.trans hpr) (hqr (φ n)) hp (hvgs (φ n)) h
  have hbw n y : 0≤w n y ∧ w n y≤1 :=
    ⟨div_nonneg (hnn _ _) (hM _).le,(div_le_one (hM _)).2 (hcap _ _)⟩
  have hmw n {x y : Space N} (hy : ‖x‖≤‖y‖) : w n y≤w n x := by
    apply div_le_div_of_nonneg_right _ (hM _).le
    apply hm
    simpa only [norm_smul] using mul_le_mul_of_nonneg_left hy (norm_nonneg (l (φ n)))
  have hE : (r-p)⁻¹*p=((N:ℝ)+α)/((N:ℝ)-α) := by
    have he : r-p=p*((N:ℝ)-α)/((N:ℝ)+α) := by dsimp [r]; field_simp <;> ring
    rw [he]; field_simp [sub_ne_zero.mpr haN.ne',show p≠0 by linarith] <;> ring
  have heq : absPow p b=fun y => (W y)^(((N:ℝ)+α)/((N:ℝ)-α)) := by
    funext y
    change |(W y)^((r-p)⁻¹)|^p=_
    rw [abs_of_nonneg (Real.rpow_nonneg (hnW y) _),←Real.rpow_mul (hnW y),hE]
  have hbc : Continuous b := W.continuous.rpow_const fun _ => Or.inr (inv_nonneg.mpr (sub_pos.mpr hpr).le)
  have hbi := limit_moment (by linarith : 0<p) hpr.le hbc hbw H hB hwl
  have hEr : (r-p)⁻¹*r=2*N/((N:ℝ)-α) := by
    have hplus : (r-p)⁻¹*r=1+(r-p)⁻¹*p := by
      have he := inv_mul_cancel₀ (sub_pos.mpr hpr).ne'
      linear_combination he
    rw [hplus,hE]; field_simp [sub_ne_zero.mpr haN.ne']; ring
  have hcrit : absPow r b=fun y => (W y)^(2*N/((N:ℝ)-α)) := by
    funext y
    change |(W y)^((r-p)⁻¹)|^r=_
    rw [abs_of_nonneg (Real.rpow_nonneg (hnW y) _),←Real.rpow_mul (hnW y),hEr]
  have hrow x := critical_row_passage hn ha haN (by linarith : 0<p) (r:=r) rfl hbw (fun n _ _ h => hmw n h) H hB hwl x
  have hInt x := critical_row_integrable hn ha haN (by linarith : 0<p) (r:=r) rfl hbw (fun n _ _ h => hmw n h) H hB hwl x
  have heqn x := tendsto_nhds_unique (hvl x) (hrow x)
  have hstrict (x : Space N) : 0<W x := by
    apply lt_of_le_of_ne (hnW x)
    intro hx
    have hz : densityPotential N α (absPow p b) x=0 := (heqn x).symm.trans hx.symm
    have hnn' y : 0≤rieszKernel N α (x-y)*absPow p b y :=
      mul_nonneg (rieszKernel_nonneg ha haN _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hzero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn') (hInt x)).1 hz
    letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
    have hne : ∀ᵐ y ∂lebesgue N, y≠x := volume.ae_ne x
    have hbad : b =ᵐ[(volume : Measure (Space N))] fun _ => 0 := by
      filter_upwards [hzero,hne] with y hy hxy
      by_contra hny
      exact (mul_pos (rieszKernel_pos_of_ne_zero ha haN (sub_ne_zero.mpr hxy.symm))
        (Real.rpow_pos_of_pos (abs_pos.mpr hny) p)).ne' hy
    have hc := congrFun (Measure.eq_of_ae_eq hbad hbc continuous_const) 0
    simpa [b,h0] using hc
  refine ⟨hstrict,hcrit ▸ hbi.1,fun x => heq ▸ heqn x,?_⟩
  intro σ e hσ he
  have hb' x : 0<b x ∧ b x≤1 := ⟨Real.rpow_pos_of_pos (hstrict x) _,le_of_tendsto (hwl x) (Eventually.of_forall fun n => (hbw n x).2)⟩
  have hP x : W x=b x^(r-p) := (Real.rpow_inv_rpow (hnW x) (sub_pos.mpr hpr).ne').symm
  exact ground_limit_cost hn ha haN (by linarith : 0<p) (hp.trans hpr) rfl (hq.comp hσ.tendsto_atTop)
    (fun n => hqr (σ n)) (fun n => hgs (σ n)) he hbc hb' hbi.1 hInt heqn hP
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.PowerMomentStrong
section
open MeasureTheory Filter TfcTf000 Topology
namespace CriticalScale
theorem pow_sub_bound {r x y : ℝ} (hr : 1≤r) (hx : 0≤x) (hy : 0≤y) :
    |x-y|^r≤x^r+y^r-2*min (x^r) (y^r) := by
  rcases le_total x y with h|h
  · have H := Real.add_rpow_le_rpow_add hx (sub_nonneg.mpr h) hr
    rw [add_sub_cancel] at H
    rw [min_eq_left (Real.rpow_le_rpow hx h (zero_le_one.trans hr)),abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    linarith
  · have H := Real.add_rpow_le_rpow_add hy (sub_nonneg.mpr h) hr
    rw [add_sub_cancel] at H
    rw [min_eq_right (Real.rpow_le_rpow hy h (zero_le_one.trans hr)),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
theorem strong_of_power_moments {N : ℕ} {r : ℝ} (hr : 1≤r) {u : ℕ → Profile N} {b : Profile N}
    (hu : ∀ n, MemLp (u n) (ENNReal.ofReal r) (lebesgue N)) (hb : MemLp b (ENNReal.ofReal r) (lebesgue N))
    (hn : ∀ n x, 0≤u n x) (hbn : ∀ x, 0≤b x)
    (hp : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (b x)))
    (hM : Tendsto (fun n => localLq r (u n)) atTop (𝓝 (localLq r b))) :
    Tendsto (fun n => eLpNorm (fun x => u n x-b x) (ENNReal.ofReal r) (lebesgue N)) atTop (𝓝 0) := by
  let μ := lebesgue N
  have hr0 := zero_lt_one.trans_le hr
  let f := fun n => absPow r (u n)
  let g := absPow r b
  let m := fun n x => min (f n x) (g x)
  have hInt {a : Profile N} (ha : MemLp a (ENNReal.ofReal r) μ) : Integrable (absPow r a) μ := by
    change Integrable (fun x => |a x|^r) μ
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hr0.le] using
      ha.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr0) ENNReal.ofReal_ne_top
  have hf n : Integrable (f n) μ := hInt (hu n)
  have hg : Integrable g μ := hInt hb
  have hmm n : Integrable (m n) μ := (hf n).inf hg
  have ht : Tendsto (fun n => ∫ y, m n y ∂μ) atTop (𝓝 (localLq r b)) := by
    apply tendsto_integral_filter_of_dominated_convergence g
    · exact Eventually.of_forall fun n => (hmm n).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun x => by
        change ‖min (f n x) (g x)‖≤g x
        rw [Real.norm_of_nonneg (le_min (show 0≤f n x from Real.rpow_nonneg (abs_nonneg _) _) (show 0≤g x from Real.rpow_nonneg (abs_nonneg _) _))]
        exact min_le_right _ _
    · exact hg
    · apply ae_of_all
      intro x
      simpa [m,g,f,absPow] using ((hp x).abs.rpow_const (p:=r) (Or.inr hr0.le)).min (tendsto_const_nhds (x:=|b x|^r))
  have hdiff n : MemLp (fun x => u n x-b x) (ENNReal.ofReal r) μ := (hu n).sub hb
  have hle n : localLq r (fun x => u n x-b x)≤localLq r (u n)+localLq r b-2*(∫ x, m n x ∂μ) := by
    change (∫ x, absPow r (fun y => u n y-b y) x ∂μ)≤(∫ x, f n x ∂μ)+(∫ x, g x ∂μ)-2*(∫ x, m n x ∂μ)
    have hsum : Integrable (fun x => f n x+g x) μ := (hf n).add hg
    rw [←integral_add (hf n) hg,←integral_const_mul,←integral_sub hsum ((hmm n).const_mul 2)]
    apply integral_mono (hInt (hdiff n)) (((hf n).add hg).sub ((hmm n).const_mul 2))
    intro x
    change |u n x-b x|^r ≤ |u n x|^r+|b x|^r-2*min (|u n x|^r) (|b x|^r)
    simpa only [abs_of_nonneg (hn n x),abs_of_nonneg (hbn x)] using pow_sub_bound hr (hn n x) (hbn x)
  have hz : Tendsto (fun n => localLq r (fun x => u n x-b x)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => localLq_nonneg _ _) hle
    simpa only [show localLq r b+localLq r b-2*localLq r b=0 by ring] using (hM.add_const (localLq r b)).sub (ht.const_mul 2)
  have hpow := hz.rpow_const (p:=r⁻¹) (Or.inr (inv_nonneg.mpr hr0.le))
  have hfinal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow
  convert hfinal using 1
  · funext n
    rw [(hdiff n).eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hr0) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hr0.le]
    rfl
  · simp [Real.zero_rpow (inv_ne_zero hr0.ne')]
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.NoLoss
section
open Filter TfcTf000 Topology MeasureTheory
namespace CriticalScale
theorem no_loss {a B e : ℝ} (ha : 0<a) (hB : 0<B) (he : e≤B)
    {M δ U m L S : ℕ → ℝ} (hMt : Tendsto M atTop atTop) (hd : ∀ n, 0≤δ n)
    (hlo : ∀ᶠ n in atTop, L n ≤ m n) (hL : Tendsto L atTop (𝓝 B))
    (hU : ∀ n, 0≤U n ∧ U n≤S n) (hS : Tendsto S atTop (𝓝 e))
    (hm : ∀ n, m n=(M n)^(-a*δ n)*U n) :
    e=B ∧ Tendsto m atTop (𝓝 B) ∧ Tendsto (fun n => δ n*Real.log (M n)) atTop (𝓝 0) := by
  let k := fun n => (M n)^(-a*δ n)
  have hk : ∀ᶠ n in atTop, 0≤k n ∧ k n≤1 := (hMt.eventually_ge_atTop 1).mono fun n h =>
    ⟨Real.rpow_nonneg (zero_le_one.trans h) _,Real.rpow_le_one_of_one_le_of_nonpos h (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (hd n))⟩
  have hms : ∀ᶠ n in atTop, m n≤S n := hk.mono fun n h => by
    rw [hm n]; exact (mul_le_of_le_one_left (hU n).1 h.2).trans (hU n).2
  have heq := le_antisymm he (le_of_tendsto_of_tendsto hL hS (hlo.and hms |>.mono fun _ h => h.1.trans h.2))
  subst e
  have hml := tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hS hlo hms
  have hk₁ : Tendsto k atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun n => L n/S n) (h:=fun _ => (1:ℝ))
    · simpa only [Pi.div_def,div_self hB.ne'] using hL.div hS hB.ne'
    · exact tendsto_const_nhds
    · filter_upwards [hk,hlo,hS.eventually (lt_mem_nhds hB)] with n h₁ h₂ h₃
      exact (div_le_iff₀ h₃).2 (h₂.trans ((hm n).le.trans (mul_le_mul_of_nonneg_left (hU n).2 h₁.1)))
    · exact hk.mono fun _ h => h.2
  have ht := (hk₁.log one_ne_zero).div_const (-a)
  refine ⟨rfl,hml,?_⟩
  apply (show Tendsto (fun n => Real.log (k n)/(-a)) atTop (𝓝 0) by simpa using ht).congr'
  filter_upwards [hMt.eventually_gt_atTop 0] with n h
  rw [show Real.log (k n)=(-a*δ n)*Real.log (M n) from Real.log_rpow h _]
  field_simp
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.GroundMassCost
section
open TfcTf000 HardCap MeasureTheory
namespace CriticalScale
theorem ground_mass_cost {a : Parameters} {v : Profile a.N} (hg : IsGroundState a v) (hp : 1<a.p) (hq : 2≤a.q) :
    massL2 v+localLq a.q v=(2*a.p*a.N/a.alpha)*energy a v := by
  have ha := hg.isAdmissible.alpha_pos
  have hp0 : 0<a.p := by linarith
  have pp := hg.2.2.1.2.2
  rw [pohozaev_eq_localEnergy] at pp
  have id : interaction a v = (2*a.p*a.N/a.alpha)*energy a v := by
    rw [energy_eq_localEnergy,div_mul_eq_mul_div,eq_div_iff ha.ne']
    field_simp [hp0.ne'] at pp ⊢
    linear_combination -pp
  rw [←ground_moment_eq hg hp (by linarith),id]
theorem intermediate_moment {N : ℕ} {α p r q : ℝ} (hr2 : 2<r) (hrq : r<q)
    {v : Profile N} (hg : IsGroundState ⟨N,α,p,q⟩ v) : localLq r v ≤ massL2 v+localLq q v := by
  have hA := hg.isSolution.1.1.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have hq0 : 0<q := by linarith
  have hB := hg.isSolution.1.2.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
  have hB' : Integrable (fun x => |v x|^q) (lebesgue N) := by simpa [ENNReal.toReal_ofReal hq0.le,Real.norm_eq_abs] using hB
  have hA' : Integrable (fun x => |v x|^2) (lebesgue N) := hA
  unfold massL2 localLq absPow
  rw [←integral_add hA' hB']
  apply integral_mono_of_nonneg (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) _) (hA'.add hB')
  apply ae_of_all
  intro x
  change |v x|^r≤|v x|^2+|v x|^q
  rcases le_total |v x| 1 with hv|hv
  · have hh := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (v x)) hv (by norm_num : (0:ℝ)≤2) hr2.le
    rw [Real.rpow_two] at hh
    exact hh.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  · exact (Real.rpow_le_rpow_of_exponent_le hv hrq.le).trans (le_add_of_nonneg_left (sq_nonneg _))
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.FatouFloor
section
open MeasureTheory Filter TfcTf000 Topology
namespace CriticalScale
theorem moment_floor {N : ℕ} {r : ℝ} (hr : 0<r) {w : ℕ → Profile N} {b : Profile N}
    (hi : ∀ n, Integrable (absPow r (w n)) (lebesgue N))
    (hb : Integrable (absPow r b) (lebesgue N))
    (hl : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (b x))) :
    ∃ L : ℕ → ℝ, (∀ n, L n≤localLq r (w n)) ∧ Tendsto L atTop (𝓝 (localLq r b)) := by
  let f := fun n => absPow r (w n)
  let g := absPow r b
  let m := fun n x => min (f n x) (g x)
  have hI n : Integrable (m n) (lebesgue N) := (hi n).inf hb
  refine ⟨fun n => ∫ x, m n x ∂lebesgue N,fun n => integral_mono (hI n) (hi n) (fun x => min_le_left _ _),?_⟩
  apply tendsto_integral_filter_of_dominated_convergence g
  · exact Eventually.of_forall fun n => (hI n).aestronglyMeasurable
  · exact Eventually.of_forall fun n => ae_of_all _ fun x => by
      change ‖min (f n x) (g x)‖≤g x
      rw [Real.norm_of_nonneg (le_min (show 0≤f n x from Real.rpow_nonneg (abs_nonneg _) _) (show 0≤g x from Real.rpow_nonneg (abs_nonneg _) _))]
      exact min_le_right _ _
  · exact hb
  · apply ae_of_all
    intro x
    simpa [m,g,f,absPow] using ((hl x).abs.rpow_const (p:=r) (Or.inr hr.le)).min (tendsto_const_nhds (x:=|b x|^r))
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.EnergyNoLoss
section
open TfcTf000 HardCap MeasureTheory Filter Topology
namespace CriticalScale
set_option maxHeartbeats 1000000 in
theorem scaled_energy_no_loss {N : ℕ} {α p r : ℝ} (hn : 0<(N:ℝ)) (ha : 0<α) (hp : 1<p)
    (hr : r=2*N*p/((N:ℝ)+α)) (hr2 : 2<r)
    {q M : ℕ → ℝ} (hqr : ∀ n, r<q n) (hM : ∀ n, 0<M n) (hMt : Tendsto M atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (v n)) {b : Profile N}
    (hJ : 0<localLq r b) (hb : Integrable (absPow r b) (lebesgue N))
    {e : ℝ} (he : Tendsto (fun n => energy ⟨N,α,p,q n⟩ (v n)) atTop (𝓝 e))
    (hceil : e≤α/(2*N*p)*localLq r b) :
    let w := fun n x => v n ((M n)^((q n-2*p)/α) • x)/M n
    (∀ n, Integrable (absPow r (w n)) (lebesgue N)) →
    (∀ x, Tendsto (fun n => w n x) atTop (𝓝 (b x))) →
    (2*p*N/α)*e=localLq r b ∧ Tendsto (fun n => localLq r (w n)) atTop (𝓝 (localLq r b)) ∧
    Tendsto (fun n => (q n-r)*Real.log (M n)) atTop (𝓝 0) := by
  intro w hi hl
  let S := fun n => massL2 (v n)+localLq (q n) (v n)
  let c := 2*p*N/α
  have hc : 0<c := div_pos (mul_pos (mul_pos two_pos (zero_lt_one.trans hp)) hn) ha
  have hcost (n : ℕ) : S n = c*energy ⟨N,α,p,q n⟩ (v n) := ground_mass_cost (a:=⟨N,α,p,q n⟩) (v:=v n) (hg n) hp (hr2.trans (hqr n)).le
  have hS : Tendsto S atTop (𝓝 (c*e)) := by
    have eqS : S=fun n => c*energy ⟨N,α,p,q n⟩ (v n) := funext hcost
    rw [eqS]
    exact he.const_mul c
  have htop : c*e≤localLq r b := by
    have hinv : c*(α/(2*N*p))=1 := by change (2*p*(N:ℝ)/α)*(α/(2*(N:ℝ)*p))=1; field_simp [ha.ne',hn.ne',(zero_lt_one.trans hp).ne'] <;> ring
    calc
      _ ≤ c*(α/(2*N*p)*localLq r b) := mul_le_mul_of_nonneg_left hceil hc.le
      _ = _ := by rw [←mul_assoc,hinv,one_mul]
  obtain ⟨L,hL,hLt⟩ := moment_floor (zero_lt_two.trans hr2) hi hb hl
  have H := no_loss (a:=(N:ℝ)/α) (m:=fun n => localLq r (w n)) (U:=fun n => localLq r (v n))
    (div_pos hn ha) hJ htop hMt (fun n => (sub_pos.mpr (hqr n)).le) (Eventually.of_forall hL) hLt
    (fun n => ⟨localLq_nonneg _ _,intermediate_moment hr2 (hqr n) (hg n)⟩) hS
    (fun n => critical_moment_identity (q:=q n) ha hn hr (hM n) (v n))
  exact H
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.InversionJacobian
section
open TfcTf000 EuclideanGeometry MeasureTheory Set
namespace CriticalScale
theorem inversion_det {N : ℕ} (c x : Space N) (R : ℝ) :
    |(fderiv ℝ (inversion c R) x).det|=((R/dist x c)^2)^N := by
  rw [fderiv_inversion]
  let K := (ℝ ∙ (x-c))ᗮ
  change |LinearMap.det (((R/dist x c)^2) • K.reflection.toLinearMap)|=_
  rw [LinearMap.det_smul,K.det_reflection,abs_mul]
  simp [Space,abs_pow,sq_abs]
theorem inversion_integral {N : ℕ} (hn : 1≤N) (c : Space N) {R : ℝ} (hR : R≠0) (g : Profile N) :
    (∫ y, g y) = ∫ y, ((R/dist y c)^2)^N*g (inversion c R y) := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let S : Set (Space N) := {c}ᶜ
  have hImg : inversion c R '' S=S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact fun h => hy ((inversion_eq_center hR).mp h)
    · intro hx
      exact ⟨inversion c R x,fun h => hx ((inversion_eq_center hR).mp h),inversion_inversion c hR x⟩
  have H := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Space N)) (f:=inversion c R)
    (f':=fun x => fderiv ℝ (inversion c R) x) (show MeasurableSet S from (measurableSet_singleton c).compl)
    (fun x hx => (hasFDerivAt_inversion (R:=R) (show x≠c from hx)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (inversion_injective c hR).injOn g
  simpa only [hImg,S,restrict_compl_singleton,inversion_det,smul_eq_mul] using H
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.KelvinCovariance
section
open TfcTf000 MeasureTheory EuclideanGeometry Filter SmallSetInteraction
namespace CriticalScale
noncomputable def kelvin {N : ℕ} (s : ℝ) (c : Space N) (R : ℝ) (f : Profile N) (x : Space N) :=
  (R/dist x c)^s*f (inversion c R x)
theorem inversion_kernel {N : ℕ} {α R : ℝ} (han : α<N) (hR : 0<R) {c x y : Space N} (hx : x≠c) (hy : y≠c) :
    rieszKernel N α (inversion c R x-inversion c R y)=
    (R/dist x c)^(α-(N:ℝ))*(R/dist y c)^(α-(N:ℝ))*rieszKernel N α (x-y) := by
  have hdist := dist_inversion_inversion hx hy R
  have hfac : R^2/(dist x c*dist y c)=(R/dist x c)*(R/dist y c) := by ring
  rw [hfac] at hdist
  have h₁ := div_pos hR (dist_pos.mpr hx)
  have h₂ := div_pos hR (dist_pos.mpr hy)
  simp only [rieszKernel_eq_norm_rpow han,←dist_eq_norm,hdist,Real.mul_rpow (mul_nonneg h₁.le h₂.le) dist_nonneg,
    Real.mul_rpow h₁.le h₂.le]
  ring
theorem kelvin_potential {N : ℕ} (hn : 1≤N) {α R : ℝ} (han : α<N) (hR : 0<R)
    (c : Space N) (f : Profile N) {x : Space N} (hx : x≠c) :
    kelvin ((N:ℝ)-α) c R (densityPotential N α f) x=densityPotential N α (kelvin ((N:ℝ)+α) c R f) x := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  unfold kelvin densityPotential lebesgue
  rw [inversion_integral hn c hR.ne' (fun y => rieszKernel N α (inversion c R x-y)*f y),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne c] with y hy
  have hx' := div_pos hR (dist_pos.mpr hx)
  have hy' := div_pos hR (dist_pos.mpr hy)
  rw [inversion_kernel han hR hx hy]
  have hcan : (R/dist x c)^((N:ℝ)-α)*(R/dist x c)^(α-(N:ℝ))=1 := by
    rw [←Real.rpow_add hx',show (N:ℝ)-α+(α-(N:ℝ))=0 by ring,Real.rpow_zero]
  have hj : ((R/dist y c)^2)^N*(R/dist y c)^(α-(N:ℝ))=(R/dist y c)^((N:ℝ)+α) := by
    rw [←Real.rpow_natCast ((R/dist y c)^2) N,←Real.rpow_two,←Real.rpow_mul hy'.le,←Real.rpow_add hy']
    congr 1; ring
  linear_combination (rieszKernel N α (x-y)*f (inversion c R y))*
    ((((R/dist y c)^2)^N*(R/dist y c)^(α-(N:ℝ)))*hcan+hj)
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.InversionShape
section
open EuclideanGeometry TfcTf000
namespace CriticalScale
noncomputable def orthogonalRadius {N : ℕ} (R : ℝ) (c : Space N) := Real.sqrt (R^2+‖c‖^2)
theorem normalized_shape_of_inversions {N : ℕ} {W : Profile N} (h0 : W 0=1)
    {m R : ℝ} (hR : 0<R) (hsym : ∀ c : Space N, c≠0 → W 0=kelvin m c (orthogonalRadius R c) W 0)
    (x : Space N) : W x=(1+‖x‖^2/R^2)^(-m/2) := by
  by_cases hx : x=0
  · simp [hx,h0]
  let t := R^2/‖x‖^2
  have hx0 := norm_pos_iff.mpr hx
  have ht : 0<t := div_pos (sq_pos_of_pos hR) (sq_pos_of_pos hx0)
  let c := (-t) • x
  have hnorm : ‖c‖=t*‖x‖ := by simp only [c,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos ht]
  have hc : c≠0 := norm_pos_iff.mp (hnorm ▸ mul_pos ht hx0)
  let S := orthogonalRadius R c
  have hS : 0<S := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _))
  have hsq : S^2=R^2+‖c‖^2 := Real.sq_sqrt (by positivity)
  have hd : 0<‖c‖ := norm_pos_iff.mpr hc
  have hcoef : (S/‖c‖)^2=1+‖x‖^2/R^2 := by
    rw [div_pow,hsq,hnorm]
    dsimp [t]
    field_simp [hR.ne',hx0.ne'] <;> ring
  have him : inversion c S (0:Space N)=x := by
    change (S/dist 0 c)^2 • ((0:Space N)-c)+c=x
    rw [dist_zero_left,zero_sub,hcoef,show -c=t • x by simp [c],smul_smul]
    change _ + (-t) • x=x
    rw [←add_smul]
    have H : (1+‖x‖^2/R^2)*t+(-t)=1 := by dsimp [t]; field_simp [hR.ne',hx0.ne']; ring
    rw [H,one_smul]
  have hh := hsym c hc
  change W 0=(S/dist 0 c)^m*W (inversion c S 0) at hh
  rw [h0,dist_zero_left,him] at hh
  have hbase := div_pos hS hd
  have hpower : (S/‖c‖)^m=(1+‖x‖^2/R^2)^(m/2) := by
    rw [←hcoef,←Real.rpow_two,←Real.rpow_mul hbase.le]
    congr 1; ring
  rw [hpower] at hh
  have hpos : 0<1+‖x‖^2/R^2 := by positivity
  rw [neg_div,Real.rpow_neg hpos.le,←one_div]
  apply (eq_div_iff (Real.rpow_pos_of_pos hpos _).ne').2
  simpa [mul_comm] using hh.symm
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.ConformalBalance
section
open TfcTf000 MeasureTheory Filter Topology Set
namespace CriticalScale
noncomputable def radialFraction {N : ℕ} (t : ℝ) (x : Space N) : ℝ :=
  ‖x‖^2/(‖x‖^2+Real.exp t)
theorem radius_balance {N : ℕ} (hn : 1≤N) {g : Profile N} (hg : Integrable g (lebesgue N))
    (hpos : 0<∫ x, g x ∂lebesgue N) :
    ∃ R : ℝ, 0<R ∧ (∫ x, (‖x‖^2/(‖x‖^2+R^2))*g x ∂lebesgue N)=(∫ x, g x ∂lebesgue N)/2 := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let F := fun t => ∫ x, radialFraction t x*g x ∂lebesgue N
  let J := ∫ x, g x ∂lebesgue N
  have bound t x : ‖radialFraction t x*g x‖≤‖g x‖ := by
    have hf : 0≤radialFraction t x := by unfold radialFraction; positivity
    rw [norm_mul,Real.norm_of_nonneg hf]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact (div_le_one (by positivity : 0<‖x‖^2+Real.exp t)).2 (le_add_of_nonneg_right (Real.exp_pos t).le)
  have meas t : AEStronglyMeasurable (fun x => radialFraction t x*g x) (lebesgue N) := by
    apply AEStronglyMeasurable.mul _ hg.aestronglyMeasurable
    exact ((continuous_norm.pow 2).div ((continuous_norm.pow 2).add continuous_const)
      (fun x => (by positivity : 0<‖x‖^2+Real.exp t).ne')).aestronglyMeasurable
  have pass {L : Filter ℝ} [L.IsCountablyGenerated] {h : Profile N}
      (hh : ∀ᵐ x ∂lebesgue N, Tendsto (fun t => radialFraction t x*g x) L (𝓝 (h x))) :
      Tendsto F L (𝓝 (∫ x, h x ∂lebesgue N)) :=
    tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall meas)
      (Eventually.of_forall fun t => ae_of_all _ (bound t)) hg.norm hh
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => pass (ae_of_all _ fun x =>
    ((continuous_const.div (continuous_const.add Real.continuous_exp) (fun t => (by positivity : 0<‖x‖^2+Real.exp t).ne')).continuousAt.tendsto.mul_const (g x)))
  have hlow : Tendsto F atTop (𝓝 0) := by
    have hh (x : Space N) : Tendsto (fun t => radialFraction t x*g x) atTop (𝓝 ((0:ℝ)*g x)) :=
      ((tendsto_const_nhds (x:=‖x‖^2)).div_atTop (tendsto_atTop_mono (fun t => le_add_of_nonneg_left (sq_nonneg ‖x‖)) Real.tendsto_exp_atTop)).mul_const _
    simpa using pass (ae_of_all _ hh)
  have hup : Tendsto F atBot (𝓝 J) := by
    apply pass
    have hne : ∀ᵐ x ∂lebesgue N, x≠0 := volume.ae_ne _
    filter_upwards [hne] with x hx
    have hz := (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'
    have h₁ := (tendsto_const_nhds (x:=‖x‖^2)).div (Real.tendsto_exp_atBot.const_add (‖x‖^2)) (by simpa using hz)
    simpa only [Pi.div_apply,radialFraction,add_zero,div_self hz,one_mul] using h₁.mul_const (g x)
  obtain ⟨t,ht⟩ := intermediate_value_univ₂_eventually₂ hc (continuous_const (y:=J/2))
    ((hlow.eventually (eventually_lt_nhds (half_pos hpos))).mono fun _ h => h.le)
    ((hup.eventually (eventually_gt_nhds (half_lt_self hpos))).mono fun _ h => h.le)
  exact ⟨Real.sqrt (Real.exp t),Real.sqrt_pos.2 (Real.exp_pos _),by simpa only [F,J,radialFraction,Real.sq_sqrt (Real.exp_pos t).le] using ht⟩
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.ConformalMoment
section
open TfcTf000 MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace CriticalScale
noncomputable def sphereTest {N : ℕ} (R : ℝ) (c y : Space N) : ℝ :=
  (‖y-c‖^2-(R^2+‖c‖^2))/(‖y‖^2+R^2)
theorem conformal_balance {N : ℕ} (hn : 1≤N) {g : Profile N} (hg : Integrable g (lebesgue N))
    (hpos : 0<∫ x,g x ∂lebesgue N) (heven : ∀ x, g (-x)=g x) :
    ∃ R : ℝ, 0<R ∧ ∀ c : Space N, Integrable (fun y => sphereTest R c y*g y) (lebesgue N) ∧
      (∫ y, sphereTest R c y*g y ∂lebesgue N)=0 := by
  obtain ⟨R,hR,hbal⟩ := radius_balance hn hg hpos
  refine ⟨R,hR,fun c => ?_⟩
  let A := fun y : Space N => ‖y‖^2/(‖y‖^2+R^2)
  let B := fun y : Space N => 2*⟪y,c⟫_ℝ/(‖y‖^2+R^2)
  have hden (y : Space N) : 0<‖y‖^2+R^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hR)
  have ha : Continuous A := (continuous_norm.pow 2).div ((continuous_norm.pow 2).add continuous_const) (fun y => (hden y).ne')
  have hb : Continuous B := (continuous_const.mul (continuous_id.inner continuous_const)).div ((continuous_norm.pow 2).add continuous_const) (fun y => (hden y).ne')
  have hA : Integrable (fun y => A y*g y) (lebesgue N) := by
    apply hg.norm.mono' (ha.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    apply ae_of_all
    intro y
    have hA0 : 0≤A y := div_nonneg (sq_nonneg _) (hden y).le
    change ‖A y*g y‖≤‖g y‖
    rw [norm_mul,Real.norm_of_nonneg hA0]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (hden y)).2 (le_add_of_nonneg_right (sq_nonneg _)))
  have hB : Integrable (fun y => B y*g y) (lebesgue N) := by
    apply (hg.norm.const_mul (‖c‖/R)).mono' (hb.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    apply ae_of_all
    intro y
    change ‖B y*g y‖≤‖c‖/R*‖g y‖
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change |2*⟪y,c⟫_ℝ/(‖y‖^2+R^2)|≤‖c‖/R
    rw [abs_div,abs_mul,abs_of_pos (hden _),abs_of_pos two_pos,div_le_div_iff₀ (hden _) hR]
    have hi := abs_real_inner_le_norm y c
    nlinarith [mul_nonneg (norm_nonneg c) (sq_nonneg (‖y‖-R)),mul_nonneg (sub_nonneg.mpr hi) hR.le]
  have heq : (fun y => sphereTest R c y*g y)=fun y => (2*(A y*g y)-g y)-B y*g y := by
    funext y
    dsimp [sphereTest,A,B]
    rw [norm_sub_sq_real]
    field_simp [(hden y).ne'] <;> ring
  rw [heq]
  have hAg : Integrable (fun y => 2*(A y*g y)-g y) (lebesgue N) := (hA.const_mul 2).sub hg
  refine ⟨hAg.sub hB,?_⟩
  have hodd : (fun y => B (-y)*g (-y))=fun y => -(B y*g y) := by
    funext y; simp only [B,inner_neg_left,norm_neg,heven]; ring
  have hzero : (∫ y, B y*g y ∂lebesgue N)=0 := by
    have hx := integral_neg_eq_self (fun y => B y*g y) (volume : Measure (Space N))
    change (∫ y, B (-y)*g (-y) ∂lebesgue N)=_ at hx
    rw [hodd,integral_neg] at hx
    change -(∫ y, B y*g y ∂lebesgue N)=(∫ y, B y*g y ∂lebesgue N) at hx
    linarith
  rw [integral_sub hAg hB,integral_sub (hA.const_mul 2) hg,integral_const_mul,hzero]
  change (∫ y, A y*g y ∂lebesgue N)=_ at hbal
  linarith
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.SphereTestFlip
section
open TfcTf000 EuclideanGeometry
open scoped InnerProductSpace
namespace CriticalScale
theorem sphere_test_flip {N : ℕ} {R : ℝ} (hR : 0<R) (c y : Space N) (hy : y≠c) :
    sphereTest R c (inversion c (orthogonalRadius R c) y) = -sphereTest R c y := by
  let S := orthogonalRadius R c
  let z := y-c
  let a := (S/dist y c)^2
  have hs : S^2=R^2+‖c‖^2 := Real.sq_sqrt (by positivity)
  have hz : 0<‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have hsp : 0<S := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _))
  have ha : 0<a := sq_pos_of_pos (div_pos hsp (dist_pos.mpr hy))
  have haz : a*‖z‖^2=R^2+‖c‖^2 := by
    dsimp [a,z]; rw [dist_eq_norm,div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 hz.ne'),hs]
  have he : inversion c S y = a • z+c := rfl
  have hb : ‖inversion c S y-c‖^2=a^2*‖z‖^2 := by rw [he,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg ha.le,mul_pow]
  have hden : ‖inversion c S y‖^2+R^2=a*(‖y‖^2+R^2) := by
    have hy' : y=z+c := (sub_add_cancel y c).symm
    rw [he,norm_add_sq_real,real_inner_smul_left,norm_smul,Real.norm_of_nonneg ha.le,mul_pow]
    rw [hy']
    rw [norm_add_sq_real]
    linear_combination (a-1)*haz
  change (‖inversion c S y-c‖^2-(R^2+‖c‖^2))/(‖inversion c S y‖^2+R^2) =
    -((‖z‖^2-(R^2+‖c‖^2))/(‖y‖^2+R^2))
  rw [hb,hden]
  have hd := add_pos_of_nonneg_of_pos (sq_nonneg ‖y‖) (sq_pos_of_pos hR)
  field_simp [ha.ne',hd.ne']
  linear_combination (a+1)*haz
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.InversionMeasure
section
open EuclideanGeometry TfcTf000 MeasureTheory Set
namespace CriticalScale
theorem inversion_integrable {N : ℕ} (hn : 1≤N) (c : Space N) {R : ℝ} (hR : R≠0) (g : Profile N) :
    Integrable g volume ↔ Integrable (fun y => ((R/dist y c)^2)^N*g (inversion c R y)) volume := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let S : Set (Space N) := {c}ᶜ
  have hImg : inversion c R '' S=S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact fun h => hy ((inversion_eq_center hR).mp h)
    · intro hx
      exact ⟨inversion c R x,fun h => hx ((inversion_eq_center hR).mp h),inversion_inversion c hR x⟩
  have H := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (volume : Measure (Space N)) (f:=inversion c R)
    (f':=fun x => fderiv ℝ (inversion c R) x) (show MeasurableSet S from (measurableSet_singleton c).compl)
    (fun x hx => (hasFDerivAt_inversion (R:=R) (show x≠c from hx)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (inversion_injective c hR).injOn g
  simpa only [IntegrableOn,hImg,S,restrict_compl_singleton,inversion_det,smul_eq_mul] using H
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.SphereExteriorIntegral
section
open TfcTf000 EuclideanGeometry MeasureTheory Set
namespace CriticalScale
theorem exterior_integral {N : ℕ} (hn : 1≤N) (c : Space N) {R : ℝ} (hR : 0<R)
    (f : Profile N) (hf : Integrable f volume) :
    let E := {x : Space N | R < dist x c}
    (∫ x, f x) = ∫ x in E, f x + ((R/dist x c)^2)^N*f (inversion c R x) := by
  intro E
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let J := fun x => ((R/dist x c)^2)^N
  let I := inversion c R
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_id.dist measurable_const)
  have hs : ∀ᵐ x ∂(volume : Measure (Space N)), dist x c ≠ R := by
    apply ae_iff.mpr
    simpa [Metric.sphere] using (Measure.addHaar_sphere_of_ne_zero (volume : Measure (Space N)) c hR.ne')
  have H := inversion_integral hn c hR.ne' (Eᶜ.indicator f)
  have heq : (fun x => J x * Eᶜ.indicator f (I x)) =ᵐ[volume]
      E.indicator (fun x => J x * f (I x)) := by
    filter_upwards [volume.ae_ne c, hs] with x hxc hxr
    have hd := dist_pos.mpr hxc
    have hi : I x ∈ Eᶜ ↔ x ∈ E := by
      change (¬R < dist (inversion c R x) c) ↔ R < dist x c
      rw [dist_inversion_center,not_lt,div_le_iff₀ hd]
      rcases lt_or_gt_of_ne hxr with h|h
      · constructor <;> intro h' <;> nlinarith [mul_pos hR (sub_pos.mpr h)]
      · constructor <;> intro h' <;> nlinarith [mul_pos hR (sub_pos.mpr h)]
    by_cases h : x∈E
    · rw [indicator_of_mem (hi.mpr h),indicator_of_mem h]
    · rw [indicator_of_notMem (fun h' => h (hi.mp h')),indicator_of_notMem h,mul_zero]
  change (∫ x, Eᶜ.indicator f x) = ∫ x, J x*Eᶜ.indicator f (I x) at H
  rw [integral_congr_ae heq,integral_indicator hE,integral_indicator hE.compl] at H
  have hj := (inversion_integrable hn c hR.ne' f).mp hf
  rw [integral_add hf.integrableOn hj.integrableOn,←H,integral_add_compl hE hf]
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.BalancedExterior
section
open TfcTf000 EuclideanGeometry MeasureTheory Set
namespace CriticalScale
theorem balanced_exterior {N : ℕ} (hn : 1≤N) (c : Space N) {R : ℝ} (hR : 0<R) (g : Profile N)
    (hi : Integrable (fun y => sphereTest R c y * g y) volume)
    (hz : (∫ y, sphereTest R c y*g y)=0) :
    let S := orthogonalRadius R c
    let E := {y : Space N | S < dist y c}
    let D := fun y => g y-((S/dist y c)^2)^N*g (inversion c S y)
    (∀ᵐ y ∂volume.restrict E, 0≤D y) ∨ (∀ᵐ y ∂volume.restrict E, D y≤0) →
    ∀ᵐ y ∂volume.restrict E, D y=0 := by
  intro S E D h
  have hs : 0<S := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _))
  have hs2 : S^2=R^2+‖c‖^2 := Real.sq_sqrt (by positivity)
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_id.dist measurable_const)
  have hm := ae_restrict_mem (μ:=(volume : Measure (Space N))) hE
  let F := fun y => sphereTest R c y*g y
  let G := fun y => sphereTest R c y*D y
  have hG (y) (hy : y∈E) : F y+((S/dist y c)^2)^N*F (inversion c S y)=G y := by
    dsimp only [F,G,D]
    rw [sphere_test_flip hR c y (dist_pos.mp (hs.trans hy))]
    ring
  have hGi : IntegrableOn G E volume :=
    (hi.add ((inversion_integrable hn c hs.ne' F).mp hi)).integrableOn.congr_fun_ae (hm.mono hG)
  have hzero : (∫ y in E, G y)=0 := by
    rw [←integral_congr_ae (hm.mono hG)]
    exact (exterior_integral hn c hs F hi).symm.trans hz
  have hpos (y) (hy : y∈E) : 0<sphereTest R c y := by
    change 0<(‖y-c‖^2-(R^2+‖c‖^2))/(‖y‖^2+R^2)
    rw [←hs2,←dist_eq_norm]
    exact div_pos (sub_pos.mpr ((sq_lt_sq₀ hs.le dist_nonneg).2 hy))
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hR))
  have hGG : G =ᵐ[volume.restrict E] 0 := by
    rcases h with h|h
    · exact (integral_eq_zero_iff_of_nonneg_ae (hm.and h |>.mono fun y hh => mul_nonneg (hpos y hh.1).le hh.2) hGi).mp hzero
    · have hh : (fun y => -G y) =ᵐ[volume.restrict E] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (hm.and h |>.mono fun y hh => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hpos y hh.1).le hh.2)) hGi.neg).mp (by rw [integral_neg,hzero,neg_zero])
      exact hh.mono fun y hy => neg_eq_zero.mp hy
  filter_upwards [hGG,hm] with y hy hyE
  exact (mul_eq_zero.mp hy).resolve_left (hpos y hyE).ne'
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.SpherePolarization
section
open TfcTf000 EuclideanGeometry MeasureTheory
namespace CriticalScale
noncomputable def spherePolar {N : ℕ} (s : ℝ) (c : Space N) (R : ℝ)
    (f : Profile N) (x : Space N) :=
  if R ≤ dist x c then max (f x) (kelvin s c R f x) else min (f x) (kelvin s c R f x)

theorem spherePolar_bounds {N : ℕ} {s R : ℝ} (hs : 0 ≤ s) (hR : 0<R) (c : Space N)
    {f : Profile N} (hf : ∀ y, 0≤f y ∧ f y≤1) (x : Space N) :
    0 ≤ spherePolar s c R f x ∧ spherePolar s c R f x≤1 := by
  have hkn : 0≤kelvin s c R f x :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg hR.le dist_nonneg) _) (hf _).1
  unfold spherePolar
  split_ifs with h
  · have hk : (R/dist x c)^s ≤ 1 :=
      Real.rpow_le_one (div_nonneg hR.le dist_nonneg) ((div_le_one (hR.trans_le h)).2 h) hs
    exact ⟨le_max_of_le_left (hf x).1, max_le (hf x).2
      ((mul_le_mul_of_nonneg_right hk (hf _).1).trans (by simpa using (hf (inversion c R x)).2))⟩
  · exact ⟨le_min (hf x).1 hkn, (min_le_left _ _).trans (hf x).2⟩
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.SpherePolarOrbit
section
open TfcTf000 EuclideanGeometry
namespace CriticalScale
theorem kelvin_twice {N : ℕ} (s : ℝ) (c : Space N) {R : ℝ} (hR : 0<R)
    (f : Profile N) {x : Space N} (hx : x≠c) :
    kelvin s c R (kelvin s c R f) x=f x := by
  have hd := dist_pos.mpr hx
  have h : R/(R^2/dist x c)= (R/dist x c)⁻¹ := by field_simp
  simp only [kelvin,dist_inversion_center,inversion_inversion c hR.ne', h,
    Real.inv_rpow (div_nonneg hR.le hd.le),←mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos (div_pos hR hd) s).ne',one_mul]

theorem kelvin_spherePolar {N : ℕ} (s : ℝ) (c : Space N) {R : ℝ} (hR : 0<R)
    (f : Profile N) {x : Space N} (hx : x≠c) :
    kelvin s c R (spherePolar s c R f) x =
    if R≤dist x c then min (f x) (kelvin s c R f x) else max (f x) (kelvin s c R f x) := by
  have hd := dist_pos.mpr hx
  have hk := Real.rpow_nonneg (div_nonneg hR.le hd.le) s
  have hinv := kelvin_twice s c hR f hx
  change (R/dist x c)^s * kelvin s c R f (inversion c R x) = f x at hinv
  change (R/dist x c)^s * spherePolar s c R f (inversion c R x) = _
  rcases lt_trichotomy R (dist x c) with h|h|h
  · have hi : ¬R≤dist (inversion c R x) c := by
      rw [dist_inversion_center,not_le,div_lt_iff₀ hd]; nlinarith [mul_pos hR (sub_pos.mpr h)]
    simp only [spherePolar,ite_eq_right hi,ite_eq_left h.le,mul_min_of_nonneg _ _ hk,hinv]
    exact min_comm _ _
  · have hi : inversion c R x=x := inversion_of_mem_sphere h.symm
    have he : kelvin s c R f x=f x := by simp [kelvin,hi,←h,hR.ne']
    simp [spherePolar,hi,he,←h,hR.ne']
  · have hi : R≤dist (inversion c R x) c := by
      rw [dist_inversion_center,le_div_iff₀ hd]; nlinarith [mul_pos hR (sub_pos.mpr h)]
    simp only [spherePolar,ite_eq_left hi,ite_eq_right (not_le.mpr h),mul_max_of_nonneg _ _ hk,hinv]
    exact max_comm _ _
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.SpherePolarMass
section
open TfcTf000 EuclideanGeometry MeasureTheory
namespace CriticalScale

theorem kelvin_power {N : ℕ} {s t R : ℝ} (hR : 0<R) (c : Space N)
    (f : Profile N) (hf : ∀ x, 0≤f x) (hst : s*t=2*(N:ℝ)) (x : Space N) :
    (kelvin s c R f x)^t = ((R/dist x c)^2)^N * (f (inversion c R x))^t := by
  have h := div_nonneg hR.le (dist_nonneg (x:=x) (y:=c))
  rw [kelvin,Real.mul_rpow (Real.rpow_nonneg h _) (hf _),←Real.rpow_mul h,hst,
    Real.rpow_mul h,Real.rpow_two,Real.rpow_natCast]

theorem spherePolar_pair_mass {N : ℕ} {s t R : ℝ} (hR : 0<R) (c : Space N)
    (f : Profile N) {x : Space N} (hx : x≠c) :
    (spherePolar s c R f x)^t + (kelvin s c R (spherePolar s c R f) x)^t =
      (f x)^t + (kelvin s c R f x)^t := by
  rw [kelvin_spherePolar s c hR f hx]
  unfold spherePolar
  split_ifs <;> rcases le_total (f x) (kelvin s c R f x) with h|h <;>
    simp [max_eq_left, max_eq_right, min_eq_left, min_eq_right,h,add_comm]
theorem measurable_spherePolar {N : ℕ} (s : ℝ) (c : Space N) (R : ℝ) {f : Profile N}
    (hf : Measurable f) : Measurable (spherePolar s c R f) := by
  have hI : Measurable (inversion c R) := by
    change Measurable (fun x : Space N => (R/dist x c)^2 • (x-c)+c)
    fun_prop
  have hk : Measurable (kelvin s c R f) :=
    (((measurable_const.div (measurable_id.dist measurable_const)).pow_const _).mul (hf.comp hI))
  exact Measurable.ite (measurableSet_le measurable_const (measurable_id.dist measurable_const))
    (hf.max hk) (hf.min hk)
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.BalancedPointwise
section
open TfcTf000 EuclideanGeometry MeasureTheory Set
namespace CriticalScale
theorem balanced_pointwise {N : ℕ} (hn : 1≤N) {R s t : ℝ} (hR : 0<R) (ht : 0<t)
    (hst : s*t=2*(N:ℝ)) (c : Space N) (hc : c≠0) (f : Profile N) (hf : Continuous f)
    (hnn : ∀ x, 0≤f x) :
    let S := orthogonalRadius R c
    let E := {y : Space N | S < dist y c}
    let k := kelvin s c S f
    let g := fun y => (f y)^t
    Integrable (fun y => sphereTest R c y*g y) volume →
    (∫ y, sphereTest R c y*g y)=0 →
    (∀ᵐ y ∂volume.restrict E, k y ≤ f y) ∨ (∀ᵐ y ∂volume.restrict E, f y ≤ k y) →
    f 0=k 0 := by
  intro S E k g hi hz horder
  have hs : 0<S := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _))
  have hkn y : 0≤k y := mul_nonneg (Real.rpow_nonneg (div_nonneg hs.le dist_nonneg) _) (hnn _)
  have hp := kelvin_power hs c f hnn hst
  have hzero := balanced_exterior hn c hR g hi hz
  have he : f =ᵐ[volume.restrict E] k := by
    apply Filter.Eventually.mono (hzero ?_)
    · intro y hy
      apply (Real.rpow_left_inj (hnn y) (hkn y) ht.ne').mp
      exact (sub_eq_zero.mp hy).trans (hp y).symm
    · rcases horder with h|h
      · left
        exact h.mono fun y hy => sub_nonneg.mpr ((hp y).symm.le.trans (Real.rpow_le_rpow (hkn y) hy ht.le))
      · right
        exact h.mono fun y hy => sub_nonpos.mpr ((Real.rpow_le_rpow (hnn y) hy ht.le).trans (hp y).le)
  have hE : IsOpen E := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hkc : ContinuousOn k E := by
    intro x hx
    have hd : 0<dist x c := hs.trans hx
    have hinv : ContinuousAt (inversion c S) x := continuousAt_const.inversion continuousAt_const continuousAt_id (dist_pos.mp hd)
    have hdiv : ContinuousAt (fun y : Space N => S/dist y c) x :=
      continuousAt_const.div (continuousAt_id.dist continuousAt_const) hd.ne'
    exact ((hdiv.rpow_const (Or.inl (div_pos hs hd).ne')).mul (hf.continuousAt.comp hinv)).continuousWithinAt
  have hpoint := Measure.eqOn_open_of_ae_eq he hE hf.continuousOn hkc
  have hn0 := norm_pos_iff.mpr hc
  have hsq : S^2=R^2+‖c‖^2 := Real.sq_sqrt (by positivity)
  have hsmall : ‖c‖<S := (sq_lt_sq₀ hn0.le hs.le).mp (by nlinarith [sq_pos_of_pos hR])
  have hmem : inversion c S 0∈E := by
    change S<dist (inversion c S 0) c
    rw [dist_inversion_center,dist_zero_left,lt_div_iff₀ hn0]
    nlinarith [mul_pos hs (sub_pos.mpr hsmall)]
  have hback := kelvin_twice s c hs f (Ne.symm hc)
  change (S/dist 0 c)^s*k (inversion c S 0)=f 0 at hback
  change f 0=(S/dist 0 c)^s*f (inversion c S 0)
  rw [hpoint hmem]
  exact hback.symm
end CriticalScale
end

end TF153Prior
