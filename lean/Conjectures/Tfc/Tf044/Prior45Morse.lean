import Conjectures.Tfc.Tf044.Prior45BaseCore
import Conjectures.Tfc.Tf039.CriticalProfileOwnPMinimum
import Conjectures.Tfc.Tf039.CriticalProfilePartialRoots
import Conjectures.Tfc.Tf044.Prior45MorseWave

-- Adapted from Goldbach Proofs Tf045.MorseRatio (Apache-2.0).
section Prior45MorseRatio
noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile TfcTf000.AlphaZero
open scoped Topology
namespace TF45
variable {N : ℕ} {p α : ℝ} {U : Profile N}

private theorem ratioIdentity (d : TF45Base.Domain N α p (2*p))
    (hu : AdmissibleFunction ⟨N,α,p,2*p⟩ U) :
    densityRestoringQuotient p (absPow p U) α = quotient ⟨N,α,p,2*p⟩ U := by
  have hp : 1 < p := d.adm.p_gt_one
  have hn : 1 ≤ N := d.adm.N_pos
  change _ = interaction (zeroParameters N p (2*p) α) U /
    (massL2 U ^ massExponent (zeroParameters N p (2*p) α) *
    localLq (2*p) U ^ localExponent (zeroParameters N p (2*p) α))
  rw [densityRestoringQuotient,density_massL2,density_m_moment (zero_lt_one.trans hp),
    critical_massExponent hn hp, critical_localExponent hn hp]
  exact congrArg (· / criticalTrialDenominator N p (massL2 U) (localLq (2*p) U) α)
    (interaction_eq_pairEnergy d.adm hu).symm

private theorem costIdentity {P : Parameters} (h : P.IsAdmissible)
    {u : Profile P.N} (C : IsPohozaevCompetitor P u) :
    (massExponent P + localExponent P)*interaction P u = 2*P.p * localEnergy P u := by
  apply mul_left_cancel₀ h.N_pos_real.ne'
  rw [←mul_assoc,exponents_dilation h]
  linear_combination -1 * ((eq_div_iff (mul_pos two_pos h.p_pos).ne').mp C.cost_balance)

private theorem ratioMoment (d : TF45Base.Domain N α p (2*p))
    (G : IsSolution ⟨N,α,p,2*p⟩ U) (C : IsPohozaevCompetitor ⟨N,α,p,2*p⟩ U) :
    p * localExponent ⟨N,α,p,2*p⟩ * massL2 U =
      massExponent ⟨N,α,p,2*p⟩ * localLq (2*p) U := by
  let P : Parameters := ⟨N,α,p,2*p⟩
  let a := massExponent P
  let b := localExponent P
  let A := massL2 U
  let B := localLq (2*p) U
  have hp : 1 < p := d.adm.p_gt_one
  have ha : 2*a+2*p*b = 2*p := exponents_amplitude d.adm
  have he := costIdentity d.adm C
  rw [G.nehari d.adm] at he
  change (a+b)*(A+B) = 2*p*(A/2+B/(2*p)) at he
  have : 0 < p := zero_lt_one.trans hp
  rw [show 2*p*(A/2+B/(2*p)) = p*A+B by field_simp] at he
  change p*b*A = a*B
  apply mul_left_cancel₀ (sub_pos.mpr hp).ne'
  linear_combination (p*A+B)/2 * ha - p * he

private theorem ratioBound (d : TF45Base.Domain N α p (2*p))
    (G : IsSolution ⟨N,α,p,2*p⟩ U) (C : IsPohozaevCompetitor ⟨N,α,p,2*p⟩ U)
    {w : Profile N} (h : AdmissibleFunction ⟨N,α,p,2*p⟩ w) (hn : NonzeroAE w)
    (hq : densityRestoringQuotient p (absPow p w) α ≤ densityRestoringQuotient p (absPow p U) α) :
    let P : Parameters := ⟨N,α,p,2*p⟩
    interaction P w / interaction P U ≤
      (localEnergy P w / localEnergy P U) ^ (massExponent P + localExponent P) := by
  intro P
  rw [ratioIdentity d h,ratioIdentity d C.1] at hq
  have h1 := momentProduct_pos h d.adm.q_pos hn
  have h2 := momentProduct_pos C.1 d.adm.q_pos C.2.1
  have h3 := C.interaction_pos d.adm
  refine le_trans (b := momentProduct P w / momentProduct P U) ?_ ?_
  · rw [div_le_div_iff₀ h3 h2, mul_comm (momentProduct P w)]
    exact (div_le_div_iff₀ h1 h2).mp hq
  exact critical_moment_product_ratio_le d.adm.p_pos (massExponent_pos d.adm)
    (localExponent_pos d.adm) (h.massL2_pos hn) (P2Mass.localLq_pos h d.adm.q_pos hn)
    (C.1.massL2_pos C.2.1) (P2Mass.localLq_pos C.1 d.adm.q_pos C.2.1) (ratioMoment d G C)

-- Use the continuous updated slope as in Tf001.GeneralRestorationVariation.
private theorem ratioJet {A B : ℝ → ℝ} {a b c v s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (he : s*b = 2*p*a)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), B t / b ≤ (A t / a)^s)
    (hc : Tendsto (fun t => (A t-a)/t) (𝓝[>] (0:ℝ)) (𝓝 c))
    (hv : Tendsto (fun t => (B t-b)/t) (𝓝[>] (0:ℝ)) (𝓝 v)) :
    0 ≤ c-v/(2*p) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hz : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have ha' : Tendsto (fun t => A t/a) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h₁ := ((hc.mul ht).add_const a).div_const a
    rw [mul_zero, zero_add, div_self ha.ne'] at h₁
    apply h₁.congr'
    filter_upwards [hz] with t htp
    rw [div_mul_cancel₀ _ htp.ne', sub_add_cancel]
  let S : ℝ → ℝ := Function.update (fun y => (y^s-1)/(y-1)) 1 s
  have hpow : HasDerivAt (fun y : ℝ => y ^ s) s 1 := by
    simpa only [Real.one_rpow, mul_one] using
      Real.hasDerivAt_rpow_const (x := 1) (p := s) (Or.inl one_ne_zero)
  have hs : ContinuousAt S 1 := by
    simpa only [S,Real.one_rpow] using hpow.continuousAt_div
  have hl : Tendsto (fun t => S (A t/a)) (𝓝[>] (0:ℝ)) (𝓝 s) := by
    simpa only [S,Function.update_self,Function.comp_def] using hs.tendsto.comp ha'
  have hS (y : ℝ) : S y * (y-1) = y^s-1 := by
    by_cases hy : y=1
    · simp [hy]
    unfold S
    rw [Function.update_of_ne hy]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hy)
  have hle : v/b ≤ s*(c/a) := by
    apply le_of_tendsto_of_tendsto (hv.div_const b) (hl.mul (hc.div_const a))
    filter_upwards [h,hz] with t hq ht'
    calc
      _ = (B t/b-1)/t := by field_simp
      _ ≤ ((A t/a)^s-1)/t := div_le_div_of_nonneg_right (sub_le_sub_right hq _) ht'.le
      _ = _ := by rw [←hS]; field_simp
  rw [div_le_iff₀ hb, show s*(c/a)*b=2*p*c by
    rw [mul_right_comm,he]; field_simp] at hle
  exact sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 2*p)).mpr (by linarith))

theorem morseRatio (d : TF45Base.Domain N α p (2*p))
    (G : IsSolution ⟨N,α,p,2*p⟩ U) (C : IsPohozaevCompetitor ⟨N,α,p,2*p⟩ U)
    {z : ℝ → Profile N} {c v : ℝ}
    (hw : ∀ᶠ t in 𝓝[>] (0:ℝ), AdmissibleFunction ⟨N,α,p,2*p⟩ (z t) ∧ NonzeroAE (z t) ∧
      densityRestoringQuotient p (absPow p (z t)) α ≤ densityRestoringQuotient p (absPow p U) α)
    (hc : Tendsto (fun t => (localEnergy ⟨N,α,p,2*p⟩ (z t)-localEnergy ⟨N,α,p,2*p⟩ U)/t)
      (𝓝[>] (0:ℝ)) (𝓝 c))
    (hv : Tendsto (fun t => (interaction ⟨N,α,p,2*p⟩ (z t)-interaction ⟨N,α,p,2*p⟩ U)/t)
      (𝓝[>] (0:ℝ)) (𝓝 v)) : 0 ≤ c-v/(2*p) := by
  let P : Parameters := ⟨N,α,p,2*p⟩
  refine ratioJet (A:=fun t => localEnergy P (z t)) (B:=fun t => interaction P (z t))
    (C.localEnergy_pos d.adm) (C.interaction_pos d.adm) d.adm.p_pos
    (costIdentity d.adm C) ?_ hc hv
  exact hw.mono fun _ h => ratioBound d G C h.1 h.2.1 h.2.2

end TF45
end
end Prior45MorseRatio

-- Adapted from Goldbach Proofs Tf045.Morse (Apache-2.0).
section Prior45Morse
namespace TF45
open TfcTf000 N11.Morse
theorem morse {N : ℕ} {p α : ℝ} (d : TF45Base.Domain N α p (2*p))
    {u v : ℝ → ℝ} (U : Slide015.Full ⟨N,α,p,2*p⟩ u v)
    (G : IsSolution ⟨N,α,p,2*p⟩ (fun x=>u ‖x‖))
    (C : IsPohozaevCompetitor ⟨N,α,p,2*p⟩ (fun x=>u ‖x‖))
    (L : MorseQ p α (absPow p (fun x : Space N => u ‖x‖)))
    {T : N11.Op N} (hw : N11.Wt N α (N11.wt p (2*p) u))
    (ht : N11.Acts α (N11.wt p (2*p) u) T) : N11.Neg T := by
  refine (morseCore d.hp d.hq U ⟨d.adm,G,C,?_⟩ hw ht).1
  intro h B c v' hh hB hb hc hv
  exact morseRatio d G C (z:=fun t=>wave ⟨N,α,p,2*p⟩ (fun x=>u ‖x‖) h (Real.sqrt t))
    (waveQ d.adm rfl G.1 G.2.2.1 hh hB hb L) hc hv
end TF45
end Prior45Morse
