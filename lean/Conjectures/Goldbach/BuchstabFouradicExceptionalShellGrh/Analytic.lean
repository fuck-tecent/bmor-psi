import Conjectures.Goldbach.BuchstabFouradicExceptionalShellGrh.Twists

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

/- Based on GrhGoldbachExceptionDensity by subfish-zhou, revision
   944da691d2d02f918c8112399310a7a406da20d1, Apache-2.0. -/
open Complex Filter MeasureTheory GoldbachDensityProgression
open scoped Topology Interval

private theorem twistIntegrand_integrable_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 0<z.re) : Integrable (fun t : ℝ => twistIntegrand χ z (vertical 2 t)) := by
  have hG := gammaKernel_vertical_integrable hz (σ:=2) (by norm_num) (by norm_num)
  have hm (t : ℝ) : twistIntegrand χ z (vertical 2 t) =
      negLogL χ (verticalPoint 2 t) * gammaKernel z (vertical 2 t) := by
    simp [twistIntegrand,negLogL,logDeriv_apply,vertical,verticalPoint,neg_div]
  simp_rw [hm]
  apply (hG.norm.const_mul rightLineBound).mono'
    ((negLogL_continuous_right χ).aestronglyMeasurable.mul hG.aestronglyMeasurable)
  refine Eventually.of_forall fun t => ?_
  simp only [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (negLogL_bound_right χ (by simp [verticalPoint])) (norm_nonneg _)

/-- Keep the exact normalization of the vertical line and avoid any additive
    loss in the pole; the tail and the horizontal edges vanish in the limit. -/
lemma rectangle_cost (G : ℂ → ℂ) (u v : ℝ) {sharp : ℂ}
    (h : sharp = (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, G (vertical 2 t)) :
    ‖sharp - rectangleBoundary (1/4) 2 u v G / (2*Real.pi*I)‖ ≤
      ‖∫ t : ℝ in u..v, G (vertical (1/4) t)‖/(2*Real.pi) +
        (‖(∫ t : ℝ, G (vertical 2 t))-(∫ t : ℝ in u..v, G (vertical 2 t))‖ +
          ‖∫ s : ℝ in (1/4)..2, G ((s:ℂ)+u*I)‖ + ‖∫ s : ℝ in (1/4)..2, G ((s:ℂ)+v*I)‖) := by
  let W := ∫ t : ℝ, G (vertical 2 t)
  let J (s : ℝ) := ∫ t : ℝ in u..v, G (vertical s t)
  let H (t : ℝ) := ∫ s : ℝ in (1/4)..2, G ((s:ℂ)+t*I)
  have he : rectangleBoundary (1/4) 2 u v G = H u-H v+I*J 2-I*J (1/4) := rfl
  have hc : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have heq : sharp - rectangleBoundary (1/4) 2 u v G / (2*Real.pi*I) =
      (I*(W-J 2)+I*J (1/4)-H u+H v)/(2*Real.pi*I) := by
    rw [h,he,Complex.real_smul]
    change (↑(1/(2*Real.pi):ℝ):ℂ)*W - _ = _
    push_cast
    field_simp [hc,I_ne_zero]
    ring
  rw [heq,norm_div,show ‖(2*Real.pi*I:ℂ)‖ = 2*Real.pi by
    simp [Real.norm_eq_abs,abs_of_pos Real.pi_pos] ]
  have h₁ := norm_add_le (I*(W-J 2)) (I*J (1/4))
  have h₂ := norm_sub_le (I*(W-J 2)+I*J (1/4)) (H u)
  have h₃ := norm_add_le (I*(W-J 2)+I*J (1/4)-H u) (H v)
  simp only [norm_mul,Complex.norm_I,one_mul] at h₁
  have ht : ‖I*(W-J 2)+I*J (1/4)-H u+H v‖ ≤ ‖J (1/4)‖+(‖W-J 2‖+‖H u‖+‖H v‖) := by
    linarith only [h₁,h₂,h₃]
  apply (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ 2*Real.pi)).trans
  rw [add_div]
  exact add_le_add le_rfl (div_le_self (by positivity) (by linarith [Real.pi_gt_three]))

variable {d : ℕ} [NeZero d]

def isZero (χ : DirichletCharacter ℂ d) (ρ : ℂ) :=
  0 < ρ.re ∧ ρ.re < 1 ∧ χ.LFunction ρ = 0

def edge (χ : DirichletCharacter ℂ d) (Z b u v : ℝ) :=
  ‖∫ t : ℝ in u..v, twistIntegrand χ (lap Z b) (vertical (1/4) t)‖/(2*Real.pi)

def atom (χ : DirichletCharacter ℂ d) (Z b : ℝ) (ρ : ℂ) :=
  (analyticOrderNatAt χ.LFunction ρ:ℝ) * ‖gammaKernel (lap Z b) ρ‖

lemma lap_re {Z : ℝ} (hz : 0 < Z) (b : ℝ) : 0 < (lap Z b).re := by
  simp [lap,hz]

theorem approximate_deviation (χ : DirichletCharacter ℂ d) (hχ : χ.IsPrimitive)
    {Z : ℝ} (hz : 0 < Z) (b : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ (A : Finset ℂ) (u v : ℝ), u < 0 ∧ 0 < v ∧ (∀ ρ ∈ A, isZero χ ρ) ∧
      deviation χ Z b ≤ (∑ ρ ∈ A, atom χ Z b ρ) + edge χ Z b u v + δ := by
  let z := lap Z b
  let G := twistIntegrand χ z
  let W := ∫ t : ℝ, G (vertical 2 t)
  have ha : 0 < z.re := lap_re hz _
  have grh := Multiplicity.zeros_checked d χ
  obtain ⟨u,v,hu,hv,hsafe,hbu,htv⟩ := gamma_good_horizontals χ hχ grh ha
  let R (n : ℕ) := ‖W-(∫ t : ℝ in u n..v n, G (vertical 2 t))‖
  let H (n : ℕ) := ‖gammaHorizontal χ z (u n)‖ + ‖gammaHorizontal χ z (v n)‖
  have hR : Tendsto R atTop (𝓝 0) := by
    have he := (intervalIntegral_tendsto_integral (twistIntegrand_integrable_right χ ha) hu hv).const_sub W
    simpa only [R,W,G,sub_self,norm_zero] using he.norm
  have hH : Tendsto H atTop (𝓝 0) := by simpa only [H,add_zero] using hbu.add htv
  have hlim : Tendsto (fun n => R n + H n) atTop (𝓝 0) := by simpa using hR.add hH
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds hd)).exists
  obtain ⟨hu',hv',hs⟩ := hsafe k
  obtain ⟨A,hA,hrect⟩ := character_weighted_rectangle_of_GRH χ (gammaKernel z)
    (fun _ hs => gammaKernel_analyticAt ha hs) (a:=1/4) (b:=2) (by norm_num)
    (by norm_num) (by norm_num) hu' hv' grh hs
  refine ⟨A,u k,v k,hu',hv',?_,?_⟩
  · intro ρ hρ
    obtain ⟨h₁,h₂,_,_,h₃⟩ := (hA ρ).mp hρ
    exact ⟨h₁,h₂,h₃⟩
  let L := ∑ ρ ∈ A, (analyticOrderNatAt χ.LFunction ρ : ℂ)*gammaKernel z ρ
  let m := if χ=1 then z⁻¹ else 0
  have hden : (2*(Real.pi:ℂ)*I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  have hmass : gammaKernel z 1 = z⁻¹ := by simp [gammaKernel,Complex.cpow_neg_one]
  have he : rectangleBoundary (1/4) 2 (u k) (v k) G / (2*Real.pi*I) = m-L := by
    rw [show rectangleBoundary (1/4) 2 (u k) (v k) G = _ from hrect,mul_div_cancel_left₀ _ hden,hmass]
  have ht := rectangle_cost G (u k) (v k) (sharp:=smoothedTwist χ z)
    (by simpa only [G,twistIntegrand,vertical,Complex.ofReal_ofNat] using smoothedTwist_eq_right_integral χ ha)
  rw [he,add_assoc (‖W - _‖)] at ht
  have hb : ‖smoothedTwist χ z - (m-L)‖ ≤ edge χ Z b (u k) (v k) + δ :=
    ht.trans (add_le_add le_rfl hk.le)
  have hL : ‖L‖ ≤ ∑ ρ ∈ A, atom χ Z b ρ := by
    apply (norm_sum_le ..).trans_eq
    simp [atom,z]
  have haux := norm_sub_le_norm_sub_add_norm_sub (smoothedTwist χ z) (m-L) m
  rw [sub_right_comm,sub_self,zero_sub,norm_neg] at haux
  change ‖smoothedTwist χ z-m‖ ≤ _
  linarith only [hL,haux,hb]

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Complex
open scoped ComplexConjugate
variable {d : ℕ} [NeZero d]

def signWeight (Z b t : ℝ) :=
  Real.sqrt (Real.pi / Real.cosh (Real.pi*t)) * ‖lap Z b‖^(-(1/2):ℝ) *
    Real.cosh ((lap Z b).arg*t)

def zeroMass (χ : DirichletCharacter ℂ d) (Z b : ℝ) (A : Finset ℂ) :=
  ∑ ρ ∈ A, (analyticOrderNatAt χ.LFunction ρ:ℝ) * signWeight Z b ρ.im

lemma atom_formula {z ρ : ℂ} (hz : 0 < z.re) (h : ρ.re = 1/2) :
    ‖gammaKernel z ρ‖ =
      Real.sqrt (Real.pi / Real.cosh (Real.pi*ρ.im)) * ‖z‖^(-(1/2):ℝ) *
        Real.exp (z.arg*ρ.im) := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hg := gamma_half_norm_sq h
  have hpow : ‖z^(-ρ)‖ = ‖z‖^(-(1/2):ℝ)*Real.exp (z.arg*ρ.im) := by
    rw [Complex.norm_cpow_of_ne_zero hn,Complex.neg_re,Complex.neg_im,h,mul_neg,
      Real.exp_neg,div_inv_eq_mul]
  rw [gammaKernel,norm_mul,hpow,← hg,Real.sqrt_sq (norm_nonneg _),mul_assoc]

lemma pair_formula {Z : ℝ} (hz : 0 < Z) (b : ℝ) (χ : DirichletCharacter ℂ d)
    {A : Finset ℂ} (hA : ∀ ρ ∈ A, isZero χ ρ) :
    (∑ ρ ∈ A, atom χ Z b ρ) + (∑ ρ ∈ A, atom χ Z (-b) ρ) = 2*zeroMass χ Z b A := by
  rw [← sum_add_distrib,zeroMass,mul_sum]
  apply sum_congr rfl
  intro ρ hρ
  obtain ⟨h1,h2,h3⟩ := hA ρ hρ
  have hs := Multiplicity.zeros_checked d χ ρ h1 h2 h3
  have ha : (lap Z b).arg ≠ Real.pi :=
    Complex.slitPlane_arg_ne_pi (Or.inl (lap_re hz b))
  rw [atom,atom,atom_formula (lap_re hz b) hs,atom_formula (lap_re hz (-b)) hs,
    mirror_lap,Complex.norm_conj,Complex.arg_conj,ite_eq_right ha,
    signWeight,Real.cosh_eq ((lap Z b).arg*ρ.im),neg_mul]
  ring

/-- The two contours need not have the same top and bottom. Their sets of
    zeros are united before taking the joint majorant. -/
theorem pair_from_zeros {Z b W D : ℝ} (hz : 0 < Z) (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) (hw : ∀ A : Finset ℂ, (∀ ρ ∈ A, isZero χ ρ) → zeroMass χ Z b A ≤ W)
    (he : ∀ u v : ℝ, u < 0 → 0 < v → edge χ Z b u v ≤ D)
    (he' : ∀ u v : ℝ, u < 0 → 0 < v → edge χ Z (-b) u v ≤ D) :
    deviation χ Z b + deviation χ Z (-b) ≤ 2*(W+D) := by
  by_contra! hh
  let δ := (deviation χ Z b + deviation χ Z (-b) - 2*(W+D))/4
  have hp : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨A,u,v,hu,hv,hA,h₁⟩ := approximate_deviation χ hχ hz b hp
  obtain ⟨B,x,y,hx,hy,hB,h₂⟩ := approximate_deviation χ hχ hz (-b) hp
  have hc : ∀ ρ ∈ A ∪ B, isZero χ ρ := by
    intro ρ h
    exact (mem_union.mp h).elim (hA ρ) (hB ρ)
  have ha : ∑ ρ ∈ A, atom χ Z b ρ ≤ ∑ ρ ∈ A ∪ B, atom χ Z b ρ :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => by unfold atom; positivity)
  have hb : ∑ ρ ∈ B, atom χ Z (-b) ρ ≤ ∑ ρ ∈ A ∪ B, atom χ Z (-b) ρ :=
    sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => by unfold atom; positivity)
  have hj := (add_le_add ha hb).trans_eq (pair_formula hz b χ hc)
  unfold δ at h₁ h₂
  linarith only [hh,h₁,h₂,hj,hw _ hc,he u v hu hv,he' x y hx hy]

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real

def ZeroCriterion (Z : ℝ) :=
  ∀ (d : ℕ) [NeZero d], (d:ℝ) ≤ cap Z →
  ∀ (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
  ∀ b : ℝ, height Z d b ≤ √Z/(23/10) →
    ∃ W D : ℝ, W+D ≤ allowance Z b ∧
    (∀ A : Finset ℂ, (∀ ρ ∈ A, isZero χ ρ) → zeroMass χ Z b A ≤ W) ∧
    (∀ u v : ℝ, u < 0 → 0 < v → edge χ Z b u v ≤ D) ∧
    (∀ u v : ℝ, u < 0 → 0 < v → edge χ Z (-b) u v ≤ D)

theorem paired_of_zeros {Z : ℝ} (hz : Large Z) (ha : ZeroCriterion Z) : PairedEstimate Z := by
  intro d inst hd χ hχ b hb
  obtain ⟨W,D,ht,hw,he,he'⟩ := ha d hd χ hχ b hb
  exact (pair_from_zeros (zero_lt_one.trans_le (large_one hz)) χ hχ hw he he').trans
    (mul_le_mul_of_nonneg_left ht (by norm_num))

theorem shell_of_zeros {Y : ℝ} (hy : ((4*10^18:ℕ):ℝ) ≤ Y)
    (ha : ZeroCriterion (scale Y)) :
    E Y - E (Y/4) ≤ 145/100*√Y*log Y^3 :=
  shell_of_paired hy (paired_of_zeros (scale_large hy) ha)

theorem obstruction {Y : ℝ} (hy : ((4*10^18:ℕ):ℝ) ≤ Y)
    (hf : 145/100*√Y*log Y^3 < E Y - E (Y/4)) :
    ∃ (d : ℕ) (_ : NeZero d), (d:ℝ) ≤ cap (scale Y) ∧
    ∃ χ : DirichletCharacter ℂ d, χ.IsPrimitive ∧
    ∃ b : ℝ, height (scale Y) d b ≤ √(scale Y)/(23/10) ∧
      2*allowance (scale Y) b < deviation χ (scale Y) b + deviation χ (scale Y) (-b) := by
  have h : ¬PairedEstimate (scale Y) := fun ha => hf.not_ge (shell_of_paired hy ha)
  unfold PairedEstimate at h
  push Not at h
  exact h
end
end PrimePairSieve.Shell
