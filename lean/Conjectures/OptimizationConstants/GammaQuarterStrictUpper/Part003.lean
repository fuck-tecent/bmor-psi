import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part000
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part002

-- 来源单元：GammaUniformChord
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure.UniformLaw
open Real Set
open scoped Interval

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chord (R y : ℝ) := sqrt (R^2 - y^2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chordEnergy (R y : ℝ) := 2 * (chord R y)^3/3 + 2 * y^2 * chord R y

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem trig_subst (g : ℝ → ℝ) (hg : Continuous g) (R u : ℝ) :
    (∫ y in -(R * sin u)..(R * sin u), g y) =
    ∫ a in -u..u, g (R * sin a) * (R * cos a) := by
  have changeVar := intervalIntegral.integral_comp_mul_deriv (a := -u) (b := u)
    (fun a _ => (Real.hasDerivAt_sin a).const_mul R) (by fun_prop) hg
  simpa [Function.comp_def] using changeVar.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chord_at {R u a : ℝ} (r : 0 ≤ R) (u0 : 0 ≤ u) (u1 : u ≤ π / 2)
    (ha : a ∈ uIcc (-u) u) : chord R (R*sin a) = R*cos a := by
  rw [uIcc_of_le (by linarith)] at ha
  have ca := Real.cos_nonneg_of_mem_Icc (show a ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [ha.1], by linarith [ha.2]⟩)
  have ident : R^2 - (R*sin a)^2 = (R*cos a)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.sin_sq_add_cos_sq a).le (sq_nonneg R),
      mul_le_mul_of_nonneg_left (Real.sin_sq_add_cos_sq a).ge (sq_nonneg R)]
  rw [chord, ident, sqrt_sq (mul_nonneg r ca)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cos4 (u : ℝ) : cos (4*u) = 2*(2*(cos u)^2-1)^2-1 := by
  rw [show 4*u = 2*(2*u) by ring, cos_two_mul, cos_two_mul]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chord_integrals {R h : ℝ} (rp : 0 < R) (hp : 0 ≤ h) (cap : h ≤ R) :
    let u := arcsin (h/R)
    (∫ y in -h..h, 2 * chord R y) = R^2*(2*u + sin (2*u)) ∧
    (∫ y in -h..h, chordEnergy R y) = R^4*(u + sin (2*u)/3 - sin (4*u)/12) := by
  intro u
  have ratio := div_nonneg hp rp.le
  have endpt : R*sin u = h := by
    dsimp [u]
    rw [sin_arcsin (by linarith) ((div_le_one rp).2 cap)]
    field_simp
  have u0 := Real.arcsin_nonneg.mpr ratio
  have u1 := Real.arcsin_le_pi_div_two (h/R)
  have two (z : ℝ) := (Real.hasDerivAt_sin (2*z)).comp z ((hasDerivAt_id z).const_mul 2)
  have four (z : ℝ) := (Real.hasDerivAt_sin (4*z)).comp z ((hasDerivAt_id z).const_mul 4)
  constructor
  · rw [← endpt, trig_subst (fun y => 2*chord R y) (by unfold chord; fun_prop)]
    have der (a : ℝ) (ha : a ∈ uIcc (-u) u) : HasDerivAt
        (fun z => R^2*(z + sin (2*z)/2)) (2*chord R (R*sin a)*(R*cos a)) a := by
      rw [chord_at rp.le u0 u1 ha]
      convert (((hasDerivAt_id a).add ((two a).div_const 2)).const_mul (R^2)) using 1
      · rfl
      rw [cos_two_mul]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (by
      apply Continuous.intervalIntegrable; unfold chord; fun_prop)]
    simp only [mul_neg, sin_neg]; ring
  · rw [← endpt, trig_subst (chordEnergy R) (by unfold chordEnergy chord; fun_prop)]
    have der (a : ℝ) (ha : a ∈ uIcc (-u) u) : HasDerivAt
        (fun z => R^4*(z/2 + sin (2*z)/6 - sin (4*z)/24))
        (chordEnergy R (R*sin a)*(R*cos a)) a := by
      rw [chordEnergy, chord_at rp.le u0 u1 ha]
      convert (((((hasDerivAt_id a).div_const 2).add ((two a).div_const 6)).sub
        ((four a).div_const 24)).const_mul (R^4)) using 1
      · rfl
      rw [cos4, cos_two_mul]
      have eqn : sin a^2 = 1-cos a^2 := by linarith [Real.sin_sq_add_cos_sq a]
      ring_nf
      rw [eqn]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (by
      apply Continuous.intervalIntegrable; unfold chordEnergy chord; fun_prop)]
    simp only [mul_neg, sin_neg]; ring

end GammaMeasure.UniformLaw

end
end

-- 来源单元：GammaAnalyticRows
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
open Filter Complex PeriodPair LSG.Weierstrass
open scoped Topology
namespace GammaMeasure

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sigma_times_wp (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    sigma L z ^ 2 * ℘[L] z =
      deriv (sigma L) z ^ 2 - sigma L z * deriv (deriv (sigma L)) z := by
  have hs := sigma_ne_zero L hz
  have h0 := (differentiable_sigma L z).hasDerivAt
  have h1 := ((differentiable_sigma L).deriv z).hasDerivAt
  have heq : zeta L =ᶠ[𝓝 z] fun w => deriv (sigma L) w / sigma L w := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
    rw [deriv_sigma L hw, mul_div_cancel_right₀ _ (sigma_ne_zero L hw)]
  have h := (hasDerivAt_zeta L hz).unique ((h1.div h0 hs).congr_of_eventuallyEq heq)
  field_simp at h
  linear_combination -h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entireMonomial (L : PeriodPair) (θ : ℂ) (a b i j : ℕ) (z : ℂ) : ℂ :=
  sigma L z^(2*a+b-2*i-j) * (deriv (sigma L) z^2 - sigma L z * deriv (deriv (sigma L)) z)^i *
    ((deriv (sigma L) z-θ*z*sigma L z)/I)^j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem differentiable_entireMonomial (L : PeriodPair) (θ : ℂ) (a b i j : ℕ) :
    Differentiable ℂ (entireMonomial L θ a b i j) := by
  unfold entireMonomial
  have h := differentiable_sigma L
  have h' := h.deriv
  have h'' := h'.deriv
  fun_prop

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem entireMonomial_eq (L : PeriodPair) (θ : ℂ) {a b i j : ℕ} (hi : i ≤ a)
    (hj : j ≤ b) {z : ℂ} (hz : z ∉ L.lattice) :
    entireMonomial L θ a b i j z =
    sigma L z^(2*a+b) * (℘[L] z)^i * ((zeta L z-θ*z)/I)^j := by
  unfold entireMonomial
  rw [← sigma_times_wp L hz, deriv_sigma L hz, ← sub_mul,
    show (zeta L z - θ*z)*sigma L z/I = sigma L z*((zeta L z-θ*z)/I) by ring]
  rw [mul_pow,mul_pow,← pow_mul]
  have hn : 2*a+b = (2*a+b-2*i-j) + 2*i + j := by omega
  conv_rhs => rw [hn,pow_add,pow_add]
  ring

namespace CM
open LSG.LemniscateIndep

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_row_value (m n : ℤ) :
    let L := lemniscatic
    let z := L.ω₁/2 + (m*L.ω₁+n*L.ω₂)
    (zeta L z - (Real.pi : ℂ)/(varpi:ℂ)^2*z)/I =
      -2*(n:ℂ)*((Real.pi : ℂ)/varpi) := by
  dsimp only
  have hΛ : (m:ℂ)*lemniscatic.ω₁+n*lemniscatic.ω₂ ∈ lemniscatic.lattice :=
    PeriodPair.mem_lattice.mpr ⟨m,n,rfl⟩
  have h := eta_eq_two_mul_zeta_half lemniscatic lemniscatic.ω₁_mem_lattice
    lemniscatic.ω₁_div_two_notMem_lattice
  rw [eta_varpi] at h
  rw [zeta_add lemniscatic hΛ,eta_lem,etaLem]
  rw [show zeta lemniscatic (lemniscatic.ω₁ / 2) = ((Real.pi / varpi : ℝ):ℂ)/2 by
    linear_combination -h/2]
  simp only [lemniscatic,ofReal_div]
  field_simp [varpi_ne_zero',I_ne_zero]
  ; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_zeta_node :
    3 * zeta equianharmonic hexNode = (2 + rhoBar) * etaRho := by
  have h := LSG.CM.zeta_mul equianharmonic cmRho.unit hexNode
  rw [hex_rotation,sub_eq_add_neg,zeta_add equianharmonic (neg_mem equianharmonic.ω₁_mem_lattice),
    eta_neg equianharmonic equianharmonic.ω₁_mem_lattice,eta_omegaRho,rho_inv] at h
  have H : (2 + rhoBar)*(1-rhoBar) = 3 := by rw [rhoBar_eq]; linear_combination -rho_sq
  linear_combination (2 + rhoBar)*h - zeta equianharmonic hexNode * H

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_row_value (m n : ℤ) :
    let L := equianharmonic
    let z := hexNode + (m*L.ω₁+n*L.ω₂)
    (zeta L z - etaRho/(omegaRho : ℂ)*z)/I =
      -2*((n:ℂ)+1/3)*((Real.pi : ℂ)/omegaRho) := by
  dsimp only
  have hΛ : (m:ℂ)*equianharmonic.ω₁+n*equianharmonic.ω₂ ∈ equianharmonic.lattice :=
    PeriodPair.mem_lattice.mpr ⟨m,n,rfl⟩
  rw [zeta_add equianharmonic hΛ,eta_rho,etaR]
  rw [show zeta equianharmonic hexNode = (2+rhoBar)*etaRho/3 by
    linear_combination hex_zeta_node/3]
  simp only [hexNode,equianharmonic,etaRho,rho,rhoBar]
  field_simp [r3_ne_zero,omegaRho_ne_zero',I_ne_zero]
  ; ring
end CM
end GammaMeasure

end
end

-- 来源单元：GammaDiskInterpolation
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
namespace GammaMeasure
open Finset
open scoped ComplexConjugate Topology

























section DiskDefinitions

variable {ι : Type*}


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def diskMu1 (I : Finset ι) (nodes : ι → ℂ) : ℝ :=
  ‖∑ s ∈ I, nodes s‖ / (I.card : ℝ)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def diskMu2 (I : Finset ι) (nodes : ι → ℂ) : ℝ :=
  (∑ s ∈ I, ‖nodes s‖ ^ 2) / (I.card : ℝ)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def diskV (I : Finset ι) (nodes : ι → ℂ) (R : ℝ) : ℝ :=
  R ^ 2 + diskMu2 I nodes + 2 * R * diskMu1 I nodes


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def diskGain (I : Finset ι) (nodes : ι → ℂ) (rstar R₀ R₁ : ℝ) : ℝ :=
  let vstar := R₀ / R₁ ^ 2
  (I.card : ℝ) *
    (Real.log (R₁ / Real.sqrt (diskV I nodes R₀)) -
      vstar * diskMu1 I nodes -
      vstar ^ 2 * diskMu2 I nodes / (2 * (1 - vstar * rstar)))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def diskCardX (I : Finset ι) (nodes : ι → ℂ) (rstar Lstar R : ℝ) : ℝ :=
  ((I.card : ℝ) - 1) / 2 *
      Real.log ((I.card : ℝ) * diskV I nodes R / ((I.card : ℝ) - 1)) +
    Real.log (R + rstar) - Lstar



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def diskG0 (I : Finset ι) (nodes : ι → ℂ)
    (rstar R₀ R₁ Lstar S₁ S₂ : ℝ) (t₀ : ℕ) : ℝ :=
  (2 * (I.card : ℝ) * (t₀ : ℝ) ^ 2) *
    Real.exp ((t₀ : ℝ) *
      (max (diskCardX I nodes rstar Lstar R₀)
          (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
        S₁ / 2 + S₂ / 4))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma log_diskG0 (I : Finset ι) (nodes : ι → ℂ) (rstar R₀ R₁ Lstar S₁ S₂ : ℝ) (t₀ : ℕ)
    (hI : I.Nonempty) (ht₀ : 0 < t₀) :
    Real.log (diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀) =
      (t₀ : ℝ) *
        (max (diskCardX I nodes rstar Lstar R₀)
            (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
          S₁ / 2 + S₂ / 4) +
      Real.log (2 * (I.card : ℝ) * (t₀ : ℝ) ^ 2) := by
  have hN : (0 : ℝ) < I.card := Nat.cast_pos.mpr (card_pos.mpr hI)
  have ht : (0 : ℝ) < t₀ := Nat.cast_pos.mpr ht₀
  unfold diskG0
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp, add_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma diskMu1_nonneg (I : Finset ι) (nodes : ι → ℂ) : 0 ≤ diskMu1 I nodes := by
  unfold diskMu1; positivity

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma diskMu2_nonneg (I : Finset ι) (nodes : ι → ℂ) : 0 ≤ diskMu2 I nodes := by
  unfold diskMu2
  exact div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma diskV_pos (I : Finset ι) (nodes : ι → ℂ) {R : ℝ} (hR : 0 < R) :
    0 < diskV I nodes R := by
  unfold diskV
  have h1 : 0 ≤ diskMu1 I nodes := diskMu1_nonneg I nodes
  have h2 : 0 ≤ diskMu2 I nodes := diskMu2_nonneg I nodes
  nlinarith [sq_pos_of_pos hR]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma disk_sum_sq_le_card_mul_V (I : Finset ι) (hI : I.Nonempty) (nodes : ι → ℂ)
    {z : ℂ} {R : ℝ} (hz : ‖z‖ = R) :
    ∑ s ∈ I, ‖z - nodes s‖ ^ 2 ≤ (I.card : ℝ) * diskV I nodes R := by
  have hN : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hI).ne'
  have hsm := disk_second_moment I nodes z
  rw [hz] at hsm
  refine hsm.trans_eq ?_
  unfold diskV diskMu1 diskMu2
  field_simp [hN]

end DiskDefinitions

section ElementaryAnalyticBounds



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma neg_log_one_sub_le {u : ℝ} (hu₀ : 0 ≤ u) (hu : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ u + u ^ 2 := by
  have hbl := blaschke_log_lower (u : ℂ) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu₀]; linarith)
  have hnorm : ‖(u : ℂ)‖ = u := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu₀]
  have h1u : ‖(1 : ℂ) - (u : ℂ)‖ = 1 - u := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [Complex.ofReal_re, hnorm, h1u] at hbl
  have hden : (1 : ℝ) ≤ 2 * (1 - u) := by linarith
  have hquad : u ^ 2 / (2 * (1 - u)) ≤ u ^ 2 :=
    div_le_self (sq_nonneg u) hden
  linarith

end ElementaryAnalyticBounds

section BlaschkeProduct

variable {ι : Type*}


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def blaschkeFactor (R₁ : ℝ) (a z : ℂ) : ℂ :=
  (R₁ : ℂ) * (z - a) / ((R₁ : ℂ) ^ 2 - conj a * z)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def blaschkeProd (I : Finset ι) (nodes : ι → ℂ) (R₁ : ℝ) (z : ℂ) : ℂ :=
  ∏ s ∈ I, blaschkeFactor R₁ (nodes s) z

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma blaschkeDenom_ne_zero {R₁ : ℝ} {a z : ℂ} (hR₁ : 0 < R₁)
    (ha : ‖a‖ < R₁) (hz : ‖z‖ ≤ R₁) :
    (R₁ : ℂ) ^ 2 - conj a * z ≠ 0 := by
  intro h
  have heq : (R₁ : ℂ) ^ 2 = conj a * z := sub_eq_zero.mp h
  have hn := congrArg norm heq
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁,
    norm_mul, Complex.norm_conj] at hn
  have hlt : ‖a‖ * ‖z‖ < R₁ ^ 2 := by
    nlinarith [norm_nonneg a, norm_nonneg z]
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma norm_blaschkeFactor_eq_one {R₁ : ℝ} {a z : ℂ} (hR₁ : 0 < R₁)
    (ha : ‖a‖ < R₁) (hz : ‖z‖ = R₁) :
    ‖blaschkeFactor R₁ a z‖ = 1 := by
  unfold blaschkeFactor
  have hden_ne : (R₁ : ℂ) ^ 2 - conj a * z ≠ 0 :=
    blaschkeDenom_ne_zero hR₁ ha hz.le
  have hsq : (R₁ : ℂ) ^ 2 = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    push_cast
    rfl
  have hfac : (R₁ : ℂ) ^ 2 - conj a * z = z * conj (z - a) := by
    rw [hsq, map_sub]
    ring
  rw [norm_div, hfac, norm_mul, norm_mul, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁, hz]
  have hpos : R₁ * ‖z - a‖ ≠ 0 := by
    have hza : z - a ≠ 0 := by
      intro h0
      have : z = a := sub_eq_zero.mp h0
      rw [this] at hz
      linarith
    exact mul_ne_zero hR₁.ne' (norm_ne_zero_iff.mpr hza)
  exact div_self hpos

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma norm_blaschkeProd_eq_one (I : Finset ι) (nodes : ι → ℂ) {R₁ : ℝ} {z : ℂ}
    (hR₁ : 0 < R₁) (hin : ∀ s ∈ I, ‖nodes s‖ < R₁) (hz : ‖z‖ = R₁) :
    ‖blaschkeProd I nodes R₁ z‖ = 1 := by
  unfold blaschkeProd
  rw [norm_prod]
  exact prod_eq_one fun s hs ↦ norm_blaschkeFactor_eq_one hR₁ (hin s hs) hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma norm_blaschkeProd_le_exp_neg_gain (I : Finset ι) (nodes : ι → ℂ)
    {rstar R₀ R₁ : ℝ} (hI : I.Nonempty) (hr : 0 ≤ rstar) (hR₀ : rstar < R₀) (hR₁ : R₀ < R₁)
    (hin : ∀ s ∈ I, ‖nodes s‖ ≤ rstar) {z : ℂ} (hz : ‖z‖ = R₀) :
    ‖blaschkeProd I nodes R₁ z‖ ≤ Real.exp (-diskGain I nodes rstar R₀ R₁) := by
  have hR₀pos : 0 < R₀ := hr.trans_lt hR₀
  have hR₁pos : 0 < R₁ := hR₀pos.trans hR₁
  have hNpos : (0 : ℝ) < I.card := Nat.cast_pos.mpr (card_pos.mpr hI)
  have hVpos : 0 < diskV I nodes R₀ := diskV_pos I nodes hR₀pos
  let vstar := R₀ / R₁ ^ 2
  have hvstar_pos : 0 < vstar := by dsimp [vstar]; positivity
  have hvr_lt : vstar * rstar < 1 := by
    dsimp [vstar]
    rw [div_mul_eq_mul_div, div_lt_one (pow_pos hR₁pos 2)]
    nlinarith
  have h1vr_pos : 0 < 1 - vstar * rstar := sub_pos.mpr hvr_lt
  let w : ι → ℂ := fun s ↦ conj (nodes s) * z / (R₁ : ℂ) ^ 2
  have hw_norm (s : ι) : ‖w s‖ = vstar * ‖nodes s‖ := by
    dsimp [w, vstar]
    rw [norm_div, norm_mul, Complex.norm_conj, hz, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁pos]
    ring
  have hw_lt (s : ι) (hs : s ∈ I) : ‖w s‖ < 1 := by
    rw [hw_norm s]
    exact (mul_le_mul_of_nonneg_left (hin s hs) hvstar_pos.le).trans_lt hvr_lt
  have hfactor (s : ι) :
      blaschkeFactor R₁ (nodes s) z = ((z - nodes s) / (R₁ : ℂ)) / (1 - w s) := by
    unfold blaschkeFactor
    dsimp [w]
    have hR₁c : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁pos.ne'
    field_simp [hR₁c]
  have hprod_eq :
      ‖blaschkeProd I nodes R₁ z‖ =
        (∏ s ∈ I, ‖z - nodes s‖) / (R₁ ^ I.card * ∏ s ∈ I, ‖1 - w s‖) := by
    unfold blaschkeProd
    simp_rw [hfactor]
    rw [norm_prod]
    simp_rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁pos]
    rw [prod_div_distrib, prod_div_distrib, prod_const, div_div]
  have hnum_le : ∏ s ∈ I, ‖z - nodes s‖ ≤ diskV I nodes R₀ ^ ((I.card : ℝ) / 2) :=
    disk_product I hI z nodes (diskV I nodes R₀) (disk_sum_sq_le_card_mul_V I hI nodes hz)
  have h1w_pos (s : ι) (hs : s ∈ I) : 0 < ‖1 - w s‖ := by
    have hlt := hw_lt s hs
    have hne : (1 : ℂ) - w s ≠ 0 := by
      intro h0
      have : w s = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one] at hlt
      exact lt_irrefl 1 hlt
    exact norm_pos_iff.mpr hne
  have hden_pos : 0 < ∏ s ∈ I, ‖1 - w s‖ := prod_pos fun s hs ↦ h1w_pos s hs
  have hden_log_lower :
      -(I.card : ℝ) * (vstar * diskMu1 I nodes +
          vstar ^ 2 * diskMu2 I nodes / (2 * (1 - vstar * rstar))) ≤
        Real.log (∏ s ∈ I, ‖1 - w s‖) := by
    rw [Real.log_prod fun s hs ↦ (h1w_pos s hs).ne']
    have hterm (s : ι) (hs : s ∈ I) :
        -(w s).re - vstar ^ 2 * ‖nodes s‖ ^ 2 / (2 * (1 - vstar * rstar)) ≤
          Real.log ‖1 - w s‖ := by
      have hbl := blaschke_log_lower (w s) (hw_lt s hs)
      have hsub : 1 - vstar * rstar ≤ 1 - ‖w s‖ := by
        rw [hw_norm s]
        nlinarith [hin s hs]
      have hfrac : ‖w s‖ ^ 2 / (2 * (1 - ‖w s‖)) ≤
          vstar ^ 2 * ‖nodes s‖ ^ 2 / (2 * (1 - vstar * rstar)) := by
        rw [hw_norm s] at hsub
        rw [hw_norm s, mul_pow]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      linarith
    have hsum := sum_le_sum hterm
    rw [sum_sub_distrib, sum_neg_distrib] at hsum
    have hre : ∑ s ∈ I, (w s).re ≤ (I.card : ℝ) * (vstar * diskMu1 I nodes) := by
      have hsum_w : ∑ s ∈ I, w s = conj (∑ s ∈ I, nodes s) * (z / (R₁ : ℂ) ^ 2) := by
        dsimp [w]
        rw [map_sum, sum_mul]
        refine sum_congr rfl fun s _ ↦ ?_
        ring
      rw [← Complex.re_sum, hsum_w]
      calc
        (conj (∑ s ∈ I, nodes s) * (z / (R₁ : ℂ) ^ 2)).re
            ≤ ‖conj (∑ s ∈ I, nodes s) * (z / (R₁ : ℂ) ^ 2)‖ := Complex.re_le_norm _
        _ = ‖∑ s ∈ I, nodes s‖ * vstar := by
            rw [norm_mul, Complex.norm_conj, norm_div, hz, norm_pow,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁pos]
        _ = (I.card : ℝ) * (vstar * diskMu1 I nodes) := by
            unfold diskMu1
            field_simp [hNpos.ne']
    have hsq_sum :
        ∑ s ∈ I, vstar ^ 2 * ‖nodes s‖ ^ 2 / (2 * (1 - vstar * rstar)) =
          (I.card : ℝ) * (vstar ^ 2 * diskMu2 I nodes / (2 * (1 - vstar * rstar))) := by
      unfold diskMu2
      rw [← sum_div, ← mul_sum]
      field_simp [hNpos.ne']
    linarith
  have hden_exp :
      Real.exp (-(I.card : ℝ) * (vstar * diskMu1 I nodes +
          vstar ^ 2 * diskMu2 I nodes / (2 * (1 - vstar * rstar)))) ≤
        ∏ s ∈ I, ‖1 - w s‖ := by
    rw [← Real.exp_log hden_pos]
    exact Real.exp_le_exp.mpr hden_log_lower
  rw [hprod_eq]
  have hstep :
      (∏ s ∈ I, ‖z - nodes s‖) / (R₁ ^ I.card * ∏ s ∈ I, ‖1 - w s‖) ≤
        diskV I nodes R₀ ^ ((I.card : ℝ) / 2) /
          (R₁ ^ I.card *
            Real.exp (-(I.card : ℝ) * (vstar * diskMu1 I nodes +
              vstar ^ 2 * diskMu2 I nodes / (2 * (1 - vstar * rstar))))) := by
    exact div_le_div₀ (by positivity) hnum_le
      (by positivity)
      (mul_le_mul_of_nonneg_left hden_exp (pow_nonneg hR₁pos.le _))
  refine hstep.trans_eq ?_
  have hrhs_pos : 0 < diskV I nodes R₀ ^ ((I.card : ℝ) / 2) /
      (R₁ ^ I.card *
        Real.exp (-(I.card : ℝ) * (vstar * diskMu1 I nodes +
          vstar ^ 2 * diskMu2 I nodes / (2 * (1 - vstar * rstar))))) := by positivity
  rw [← Real.exp_log hrhs_pos]
  congr 1
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hVpos,
    Real.log_mul (pow_ne_zero _ hR₁pos.ne') (Real.exp_ne_zero _),
    Real.log_pow, Real.log_exp]
  unfold diskGain
  dsimp only [vstar]
  rw [Real.log_div hR₁pos.ne' (Real.sqrt_pos.mpr hVpos).ne', Real.log_sqrt hVpos.le]
  ring

end BlaschkeProduct

section CardinalPolynomials

variable {ι : Type*} [DecidableEq ι]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def lagrangePoly (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) (z : ℂ) : ℂ :=
  ∏ s ∈ I.erase w₀, (z - nodes s) / (nodes w₀ - nodes s)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def lagrangeInvPow (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) (t₀ : ℕ) (ζ : ℂ) : ℂ :=
  (lagrangePoly I nodes w₀ (nodes w₀ + ζ))⁻¹ ^ t₀


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cardinalCoeff (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) (t₀ l : ℕ) : ℂ :=
  iteratedDeriv l (lagrangeInvPow I nodes w₀ t₀) 0 / (l.factorial : ℂ)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def hermiteCardinal (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) (t₀ t : ℕ)
    (z : ℂ) : ℂ :=
  lagrangePoly I nodes w₀ z ^ t₀ * (z - nodes w₀) ^ t *
    ∑ l ∈ range (t₀ - t), cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def hermiteInterpolant (I : Finset ι) (nodes : ι → ℂ) (t₀ : ℕ)
    (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ w₀ ∈ I, ∑ t ∈ range t₀,
    (iteratedDeriv t G (nodes w₀) / (t.factorial : ℂ)) *
      hermiteCardinal I nodes w₀ t₀ t z

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma differentiable_finset_prod {α : Type*} (s : Finset α)
    (f : α → ℂ → ℂ) (hf : ∀ a ∈ s, Differentiable ℂ (f a)) :
    Differentiable ℂ (fun z ↦ ∏ a ∈ s, f a z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (mem_insert_of_mem hb))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma differentiable_finset_sum {α : Type*} (s : Finset α)
    (f : α → ℂ → ℂ) (hf : ∀ a ∈ s, Differentiable ℂ (f a)) :
    Differentiable ℂ (fun z ↦ ∑ a ∈ s, f a z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (mem_insert_of_mem hb))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lagrangePoly_differentiable (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) :
    Differentiable ℂ (lagrangePoly I nodes w₀) := by
  unfold lagrangePoly
  exact differentiable_finset_prod _ _ fun s _ ↦
    (differentiable_id.sub (differentiable_const _)).div_const _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hermiteCardinal_differentiable (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) (t₀ t : ℕ) :
    Differentiable ℂ (hermiteCardinal I nodes w₀ t₀ t) := by
  unfold hermiteCardinal
  refine (((lagrangePoly_differentiable I nodes w₀).pow t₀).mul
    ((differentiable_id.sub (differentiable_const _)).pow t)).mul ?_
  exact differentiable_finset_sum _ _ fun l _ ↦
    (differentiable_const _).mul ((differentiable_id.sub (differentiable_const _)).pow l)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hermiteInterpolant_differentiable (I : Finset ι) (nodes : ι → ℂ) (t₀ : ℕ) (G : ℂ → ℂ) :
    Differentiable ℂ (hermiteInterpolant I nodes t₀ G) := by
  unfold hermiteInterpolant
  exact differentiable_finset_sum _ _ fun w₀ _ ↦
    differentiable_finset_sum _ _ fun t _ ↦
      (differentiable_const _).mul (hermiteCardinal_differentiable I nodes w₀ t₀ t)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma norm_lagrangePoly_le (I : Finset ι) (nodes : ι → ℂ) {w₀ : ι}
    {rstar Lstar R : ℝ} (hN : 2 ≤ I.card) (hw₀ : w₀ ∈ I) (hr : 0 ≤ rstar) (hR : 0 < R)
    (hsep : ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖)
    (hL : Lstar ≤ ∑ s ∈ I.erase w₀, Real.log ‖nodes w₀ - nodes s‖)
    {z : ℂ} (hz : ‖z‖ = R) :
    ‖lagrangePoly I nodes w₀ z‖ ≤ Real.exp (diskCardX I nodes rstar Lstar R) / (R + rstar) := by
  have hI : I.Nonempty := ⟨w₀, hw₀⟩
  have hcard_erase : (I.erase w₀).card = I.card - 1 := card_erase_of_mem hw₀
  have hcard_pos : 0 < (I.erase w₀).card := by omega
  have hI' : (I.erase w₀).Nonempty := card_pos.mp hcard_pos
  have hN1_pos : (0 : ℝ) < (I.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ I.card := by exact_mod_cast hN
    linarith
  have hcard_cast : ((I.erase w₀).card : ℝ) = (I.card : ℝ) - 1 := by
    rw [hcard_erase, Nat.cast_sub (by omega : 1 ≤ I.card), Nat.cast_one]
  have hVpos : 0 < diskV I nodes R := diskV_pos I nodes hR
  have hNpos : (0 : ℝ) < I.card := by
    have : (2 : ℝ) ≤ I.card := by exact_mod_cast hN
    linarith
  have hsum_erase :
      ∑ s ∈ I.erase w₀, ‖z - nodes s‖ ^ 2 ≤
        ((I.erase w₀).card : ℝ) * ((I.card : ℝ) * diskV I nodes R / ((I.card : ℝ) - 1)) := by
    rw [hcard_cast, mul_div_cancel₀ _ hN1_pos.ne']
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset w₀ I) fun _ _ _ ↦ sq_nonneg _).trans
      (disk_sum_sq_le_card_mul_V I hI nodes hz)
  have hnum_le :
      ∏ s ∈ I.erase w₀, ‖z - nodes s‖ ≤
        ((I.card : ℝ) * diskV I nodes R / ((I.card : ℝ) - 1)) ^ (((I.card : ℝ) - 1) / 2) := by
    have hdp := disk_product (I.erase w₀) hI' z nodes
      ((I.card : ℝ) * diskV I nodes R / ((I.card : ℝ) - 1)) hsum_erase
    rwa [hcard_cast] at hdp
  have hdiff_pos (s : ι) (hs : s ∈ I.erase w₀) : 0 < ‖nodes w₀ - nodes s‖ :=
    lt_of_lt_of_le (by norm_num) (hsep s hs)
  have hden_pos : 0 < ∏ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖ :=
    prod_pos fun s hs ↦ hdiff_pos s hs
  have hden_lower : Real.exp Lstar ≤ ∏ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖ := by
    rw [← Real.exp_log hden_pos, Real.log_prod fun s hs ↦ (hdiff_pos s hs).ne']
    exact Real.exp_le_exp.mpr hL
  unfold lagrangePoly
  rw [norm_prod]
  simp_rw [norm_div]
  rw [prod_div_distrib]
  have hquot :
      (∏ s ∈ I.erase w₀, ‖z - nodes s‖) / (∏ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖) ≤
        ((I.card : ℝ) * diskV I nodes R / ((I.card : ℝ) - 1)) ^ (((I.card : ℝ) - 1) / 2) /
          Real.exp Lstar :=
    div_le_div₀ (by positivity) hnum_le (Real.exp_pos _) hden_lower
  refine hquot.trans_eq ?_
  have hRr_pos : 0 < R + rstar := by linarith
  have hbase_pos : 0 < (I.card : ℝ) * diskV I nodes R / ((I.card : ℝ) - 1) := by positivity
  unfold diskCardX
  rw [Real.exp_sub, Real.exp_add, Real.exp_log hRr_pos,
    Real.rpow_def_of_pos hbase_pos, mul_comm (Real.log _)]
  field_simp [hRr_pos.ne']

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lagrangePoly_shift_ne_zero (I : Finset ι) (nodes : ι → ℂ) {w₀ : ι}
    (hsep : ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖) {ζ : ℂ} (hζ : ‖ζ‖ < 2) :
    lagrangePoly I nodes w₀ (nodes w₀ + ζ) ≠ 0 := by
  unfold lagrangePoly
  rw [prod_ne_zero_iff]
  intro s hs
  have h2 : 2 ≤ ‖nodes w₀ - nodes s‖ := hsep s hs
  have hden : nodes w₀ - nodes s ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h2; linarith
  have hnum : nodes w₀ + ζ - nodes s ≠ 0 := by
    intro h0
    have heq : nodes w₀ - nodes s = -ζ := by
      have : (nodes w₀ - nodes s) + ζ = 0 := by
        simpa only [add_sub_right_comm] using h0
      exact eq_neg_of_add_eq_zero_left this
    rw [heq, norm_neg] at h2
    linarith
  exact div_ne_zero hnum hden

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lagrangeInvPow_differentiableOn (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) (t₀ : ℕ)
    (hsep : ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖) :
    DifferentiableOn ℂ (lagrangeInvPow I nodes w₀ t₀) (Metric.ball 0 2) := by
  intro ζ hζ
  have hnorm : ‖ζ‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
  have hne : lagrangePoly I nodes w₀ (nodes w₀ + ζ) ≠ 0 :=
    lagrangePoly_shift_ne_zero I nodes hsep hnorm
  have hd : DifferentiableAt ℂ (fun ξ ↦ lagrangePoly I nodes w₀ (nodes w₀ + ξ)) ζ :=
    ((lagrangePoly_differentiable I nodes w₀).comp
      ((differentiable_const _).add differentiable_id)).differentiableAt
  exact ((hd.inv hne).pow t₀).differentiableWithinAt

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma norm_lagrangeInvPow_le (I : Finset ι) (nodes : ι → ℂ) {w₀ : ι}
    {S₁ S₂ : ℝ} (t₀ : ℕ)
    (hsep : ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖)
    (hS₁ : ∑ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖⁻¹ ≤ S₁ / 2)
    (hS₂ : ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹) ^ 2 ≤ S₂ / 4)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ‖lagrangeInvPow I nodes w₀ t₀ ζ‖ ≤ Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)) := by
  unfold lagrangeInvPow lagrangePoly
  rw [norm_pow, norm_inv, norm_prod]
  have hfactor (s : ι) (hs : s ∈ I.erase w₀) :
      1 - ‖nodes w₀ - nodes s‖⁻¹ ≤ ‖(nodes w₀ + ζ - nodes s) / (nodes w₀ - nodes s)‖ := by
    have h2 : 2 ≤ ‖nodes w₀ - nodes s‖ := hsep s hs
    have hne : nodes w₀ - nodes s ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h2; linarith
    have heq : (nodes w₀ + ζ - nodes s) / (nodes w₀ - nodes s) =
        1 + ζ / (nodes w₀ - nodes s) := by
      field_simp [hne]; ring
    rw [heq]
    have htri : 1 - ‖ζ / (nodes w₀ - nodes s)‖ ≤ ‖(1 : ℂ) + ζ / (nodes w₀ - nodes s)‖ := by
      have h1 := norm_add_le ((1 : ℂ) + ζ / (nodes w₀ - nodes s)) (-(ζ / (nodes w₀ - nodes s)))
      rw [add_neg_cancel_right, norm_one, norm_neg] at h1
      linarith
    have hdiv : ‖ζ / (nodes w₀ - nodes s)‖ ≤ ‖nodes w₀ - nodes s‖⁻¹ := by
      rw [norm_div, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg _)) hζ
    linarith
  have hu_pos (s : ι) (hs : s ∈ I.erase w₀) : 0 < 1 - ‖nodes w₀ - nodes s‖⁻¹ := by
    have h2 : 2 ≤ ‖nodes w₀ - nodes s‖ := hsep s hs
    have hhalf : ‖nodes w₀ - nodes s‖⁻¹ ≤ 1 / 2 :=
      inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h2)
    linarith
  have hprod_ge :
      ∏ s ∈ I.erase w₀, (1 - ‖nodes w₀ - nodes s‖⁻¹) ≤
        ∏ s ∈ I.erase w₀, ‖(nodes w₀ + ζ - nodes s) / (nodes w₀ - nodes s)‖ :=
    prod_le_prod₀ (fun s hs ↦ (hu_pos s hs).le) hfactor
  have hprod_pos : 0 < ∏ s ∈ I.erase w₀, (1 - ‖nodes w₀ - nodes s‖⁻¹) :=
    prod_pos hu_pos
  have hlog_bound :
      -Real.log (∏ s ∈ I.erase w₀, (1 - ‖nodes w₀ - nodes s‖⁻¹)) ≤ S₁ / 2 + S₂ / 4 := by
    rw [Real.log_prod fun s hs ↦ (hu_pos s hs).ne', ← sum_neg_distrib]
    have hterm (s : ι) (hs : s ∈ I.erase w₀) :
        -Real.log (1 - ‖nodes w₀ - nodes s‖⁻¹) ≤
          ‖nodes w₀ - nodes s‖⁻¹ + (‖nodes w₀ - nodes s‖⁻¹) ^ 2 := by
      have h2 : 2 ≤ ‖nodes w₀ - nodes s‖ := hsep s hs
      have hhalf : ‖nodes w₀ - nodes s‖⁻¹ ≤ 1 / 2 :=
        inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h2)
      exact neg_log_one_sub_le (inv_nonneg.mpr (norm_nonneg _)) hhalf
    calc
      ∑ s ∈ I.erase w₀, -Real.log (1 - ‖nodes w₀ - nodes s‖⁻¹)
          ≤ ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹ + (‖nodes w₀ - nodes s‖⁻¹) ^ 2) :=
            sum_le_sum hterm
      _ = (∑ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖⁻¹) +
            ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹) ^ 2 := sum_add_distrib
      _ ≤ S₁ / 2 + S₂ / 4 := add_le_add hS₁ hS₂
  have hinv_le :
      (∏ s ∈ I.erase w₀, ‖(nodes w₀ + ζ - nodes s) / (nodes w₀ - nodes s)‖)⁻¹ ≤
        Real.exp (S₁ / 2 + S₂ / 4) := by
    calc
      (∏ s ∈ I.erase w₀, ‖(nodes w₀ + ζ - nodes s) / (nodes w₀ - nodes s)‖)⁻¹
          ≤ (∏ s ∈ I.erase w₀, (1 - ‖nodes w₀ - nodes s‖⁻¹))⁻¹ :=
            inv_anti₀ hprod_pos hprod_ge
      _ = Real.exp (-Real.log (∏ s ∈ I.erase w₀, (1 - ‖nodes w₀ - nodes s‖⁻¹))) := by
            rw [Real.exp_neg, Real.exp_log hprod_pos]
      _ ≤ Real.exp (S₁ / 2 + S₂ / 4) := Real.exp_le_exp.mpr hlog_bound
  calc
    ((∏ s ∈ I.erase w₀, ‖(nodes w₀ + ζ - nodes s) / (nodes w₀ - nodes s)‖)⁻¹) ^ t₀
        ≤ (Real.exp (S₁ / 2 + S₂ / 4)) ^ t₀ :=
          pow_le_pow_left₀ (inv_nonneg.mpr (prod_nonneg fun _ _ ↦ norm_nonneg _)) hinv_le t₀
    _ = Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)) := by rw [← Real.exp_nat_mul]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma norm_cardinalCoeff_le (I : Finset ι) (nodes : ι → ℂ) {w₀ : ι}
    {S₁ S₂ : ℝ} (t₀ l : ℕ)
    (hsep : ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖)
    (hS₁ : ∑ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖⁻¹ ≤ S₁ / 2)
    (hS₂ : ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹) ^ 2 ≤ S₂ / 4) :
    ‖cardinalCoeff I nodes w₀ t₀ l‖ ≤ Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)) := by
  unfold cardinalCoeff
  have hdiff : DiffContOnCl ℂ (lagrangeInvPow I nodes w₀ t₀) (Metric.ball 0 1) := by
    have hd2 := lagrangeInvPow_differentiableOn I nodes w₀ t₀ hsep
    refine ⟨hd2.mono (Metric.ball_subset_ball (by norm_num)), ?_⟩
    rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
    exact hd2.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num))
  have hsphere (ζ : ℂ) (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
      ‖lagrangeInvPow I nodes w₀ t₀ ζ‖ ≤ Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)) := by
    have h1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    exact norm_lagrangeInvPow_le I nodes t₀ hsep hS₁ hS₂ h1.le
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l
    (by norm_num : (0 : ℝ) < 1) hdiff hsphere
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  simpa [mul_comm] using hbound

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma norm_hermiteInterpolant_le (I : Finset ι) (nodes : ι → ℂ)
    {rstar Lstar S₁ S₂ R J₀ : ℝ} {t₀ : ℕ}
    (hN : 2 ≤ I.card) (hr : 0 ≤ rstar) (hR : 0 < R) (hRr1 : 1 ≤ R + rstar) (hJ₀ : 0 ≤ J₀)
    (hin : ∀ s ∈ I, ‖nodes s‖ ≤ rstar)
    (hsep : ∀ w₀ ∈ I, ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖)
    (hL : ∀ w₀ ∈ I, Lstar ≤ ∑ s ∈ I.erase w₀, Real.log ‖nodes w₀ - nodes s‖)
    (hS₁ : ∀ w₀ ∈ I, ∑ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖⁻¹ ≤ S₁ / 2)
    (hS₂ : ∀ w₀ ∈ I, ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹) ^ 2 ≤ S₂ / 4)
    (G : ℂ → ℂ)
    (hJets : ∀ s ∈ I, ∀ l < t₀, ‖iteratedDeriv l G (nodes s) / (l.factorial : ℂ)‖ ≤ J₀)
    {z : ℂ} (hz : ‖z‖ = R) :
    ‖hermiteInterpolant I nodes t₀ G z‖ ≤
      (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
        Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R + S₁ / 2 + S₂ / 4)) * J₀ := by
  have hRr_pos : 0 < R + rstar := by linarith
  have hcard_bound (w₀ : ι) (hw₀ : w₀ ∈ I) (t : ℕ) (ht : t < t₀) :
      ‖hermiteCardinal I nodes w₀ t₀ t z‖ ≤
        (t₀ : ℝ) * Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R + S₁ / 2 + S₂ / 4)) := by
    unfold hermiteCardinal
    have hA := norm_lagrangePoly_le I nodes hN hw₀ hr hR (hsep w₀ hw₀) (hL w₀ hw₀) hz
    have hzw : ‖z - nodes w₀‖ ≤ R + rstar := by
      calc
        ‖z - nodes w₀‖ ≤ ‖z‖ + ‖nodes w₀‖ := norm_sub_le _ _
        _ ≤ R + rstar := by rw [hz]; linarith [hin w₀ hw₀]
    have hsum_inner :
        ‖(z - nodes w₀) ^ t *
            ∑ l ∈ range (t₀ - t), cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l‖ ≤
          (t₀ : ℝ) * ((R + rstar) ^ t₀ * Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4))) := by
      rw [mul_sum]
      refine (norm_sum_le _ _).trans ?_
      have hterm (l : ℕ) (hl : l ∈ range (t₀ - t)) :
          ‖(z - nodes w₀) ^ t * (cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l)‖ ≤
            (R + rstar) ^ t₀ * Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)) := by
        have hlt : t + l < t₀ := by
          have := mem_range.mp hl
          omega
        rw [show (z - nodes w₀) ^ t * (cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l) =
            (z - nodes w₀) ^ (t + l) * cardinalCoeff I nodes w₀ t₀ l by rw [pow_add]; ring,
          norm_mul, norm_pow]
        have hpow : ‖z - nodes w₀‖ ^ (t + l) ≤ (R + rstar) ^ t₀ :=
          (pow_le_pow_left₀ (norm_nonneg _) hzw (t + l)).trans
            (pow_le_pow_right₀ hRr1 hlt.le)
        exact mul_le_mul hpow
          (norm_cardinalCoeff_le I nodes t₀ l (hsep w₀ hw₀) (hS₁ w₀ hw₀) (hS₂ w₀ hw₀))
          (norm_nonneg _) (pow_nonneg hRr_pos.le _)
      calc
        ∑ l ∈ range (t₀ - t),
            ‖(z - nodes w₀) ^ t * (cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l)‖
            ≤ ∑ _l ∈ range (t₀ - t),
                (R + rstar) ^ t₀ * Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)) := sum_le_sum hterm
        _ = ((t₀ - t : ℕ) : ℝ) * ((R + rstar) ^ t₀ * Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4))) := by
              simp
        _ ≤ (t₀ : ℝ) * ((R + rstar) ^ t₀ * Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4))) := by
              gcongr
              exact Nat.sub_le t₀ t
    rw [mul_assoc, norm_mul, norm_pow]
    have hApow : ‖lagrangePoly I nodes w₀ z‖ ^ t₀ ≤
        Real.exp ((t₀ : ℝ) * diskCardX I nodes rstar Lstar R) / (R + rstar) ^ t₀ := by
      calc
        ‖lagrangePoly I nodes w₀ z‖ ^ t₀
            ≤ (Real.exp (diskCardX I nodes rstar Lstar R) / (R + rstar)) ^ t₀ :=
              pow_le_pow_left₀ (norm_nonneg _) hA t₀
        _ = Real.exp ((t₀ : ℝ) * diskCardX I nodes rstar Lstar R) / (R + rstar) ^ t₀ := by
              rw [div_pow, ← Real.exp_nat_mul]
    calc
      ‖lagrangePoly I nodes w₀ z‖ ^ t₀ *
          ‖(z - nodes w₀) ^ t *
            ∑ l ∈ range (t₀ - t), cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l‖
          ≤ (Real.exp ((t₀ : ℝ) * diskCardX I nodes rstar Lstar R) / (R + rstar) ^ t₀) *
              ((t₀ : ℝ) * ((R + rstar) ^ t₀ * Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)))) :=
            mul_le_mul hApow hsum_inner (norm_nonneg _) (by positivity)
      _ = (t₀ : ℝ) * Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R + S₁ / 2 + S₂ / 4)) := by
            have hne : (R + rstar) ^ t₀ ≠ 0 := pow_ne_zero t₀ hRr_pos.ne'
            rw [show (t₀ : ℝ) * (diskCardX I nodes rstar Lstar R + S₁ / 2 + S₂ / 4) =
                (t₀ : ℝ) * diskCardX I nodes rstar Lstar R + (t₀ : ℝ) * (S₁ / 2 + S₂ / 4) by ring,
              Real.exp_add]
            field_simp [hne]
  unfold hermiteInterpolant
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ w₀ ∈ I, ‖∑ t ∈ range t₀,
        (iteratedDeriv t G (nodes w₀) / (t.factorial : ℂ)) * hermiteCardinal I nodes w₀ t₀ t z‖
        ≤ ∑ w₀ ∈ I, ∑ t ∈ range t₀,
            J₀ * ((t₀ : ℝ) *
              Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R + S₁ / 2 + S₂ / 4))) := by
          refine sum_le_sum fun w₀ hw₀ ↦ (norm_sum_le _ _).trans (sum_le_sum fun t ht ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul (hJets w₀ hw₀ t (mem_range.mp ht))
            (hcard_bound w₀ hw₀ t (mem_range.mp ht)) (norm_nonneg _) hJ₀
    _ = (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
          Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R + S₁ / 2 + S₂ / 4)) * J₀ := by
          simp only [sum_const, card_range, nsmul_eq_mul]
          ring

end CardinalPolynomials

section JetMatching

variable {ι : Type*} [DecidableEq ι]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iteratedDeriv_pow_sub_at_self (k m : ℕ) (a : ℂ) :
    iteratedDeriv k (fun z : ℂ ↦ (z - a) ^ m) a = if k = m then (m.factorial : ℂ) else 0 := by
  have h := congrFun (iteratedDeriv_comp_sub_const k (fun z : ℂ ↦ z ^ m) a) a
  rw [sub_self, iteratedDeriv_fun_pow_zero] at h
  rw [h]
  split_ifs <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iteratedDeriv_pow_sub_mul_eq_zero {k m : ℕ} {a : ℂ} {q : ℂ → ℂ}
    (hq : ContDiffAt ℂ k q a) (hkm : k < m) :
    iteratedDeriv k (fun z : ℂ ↦ (z - a) ^ m * q z) a = 0 := by
  have hp : ContDiffAt ℂ k (fun z : ℂ ↦ (z - a) ^ m) a :=
    ((contDiff_id.sub contDiff_const).pow m).contDiffAt
  rw [iteratedDeriv_fun_mul hp hq]
  refine sum_eq_zero fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hne : i ≠ m := ne_of_lt (hik.trans_lt hkm)
  rw [iteratedDeriv_pow_sub_at_self, ite_eq_right hne, mul_zero, zero_mul]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iteratedDeriv_pow_sub_mul_self {n : ℕ} {a : ℂ} {g : ℂ → ℂ}
    (hg : ContDiffAt ℂ n g a) :
    iteratedDeriv n (fun z : ℂ ↦ (z - a) ^ n * g z) a = (n.factorial : ℂ) * g a := by
  have hp : ContDiffAt ℂ n (fun z : ℂ ↦ (z - a) ^ n) a :=
    ((contDiff_id.sub contDiff_const).pow n).contDiffAt
  rw [iteratedDeriv_fun_mul hp hg]
  rw [sum_eq_single n]
  · simp [iteratedDeriv_pow_sub_at_self]
  · intro i hi hne
    rw [iteratedDeriv_pow_sub_at_self, ite_eq_right hne, mul_zero, zero_mul]
  · intro hn
    exact absurd (mem_range.mpr (Nat.lt_succ_self n)) hn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iteratedDeriv_hermiteCardinal_ne (I : Finset ι) (nodes : ι → ℂ) {w₀ s : ι}
    {t₀ t k : ℕ} (hs : s ∈ I) (hne : s ≠ w₀) (hk : k < t₀) :
    iteratedDeriv k (hermiteCardinal I nodes w₀ t₀ t) (nodes s) = 0 := by
  have hsmem : s ∈ I.erase w₀ := mem_erase.mpr ⟨hne, hs⟩
  let Q : ℂ → ℂ := fun z ↦
    ((nodes w₀ - nodes s)⁻¹ *
        ∏ u ∈ (I.erase w₀).erase s, (z - nodes u) / (nodes w₀ - nodes u)) ^ t₀ *
      (z - nodes w₀) ^ t *
      ∑ l ∈ range (t₀ - t), cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l
  have hQdiff : Differentiable ℂ Q := by
    dsimp [Q]
    refine (((((differentiable_const _).mul
      (differentiable_finset_prod _ _ fun u _ ↦
        (differentiable_id.sub (differentiable_const _)).div_const _)).pow t₀).mul
      ((differentiable_id.sub (differentiable_const _)).pow t)).mul
      (differentiable_finset_sum _ _ fun l _ ↦
        (differentiable_const _).mul ((differentiable_id.sub (differentiable_const _)).pow l)))
  have hQcont : ContDiffAt ℂ k Q (nodes s) :=
    (hQdiff.differentiableOn.contDiffOn isOpen_univ).contDiffAt Filter.univ_mem
  have heq : hermiteCardinal I nodes w₀ t₀ t = fun z ↦ (z - nodes s) ^ t₀ * Q z := by
    funext z
    unfold hermiteCardinal lagrangePoly
    rw [← mul_prod_erase (I.erase w₀) _ hsmem]
    dsimp [Q]
    have hfac :
        ((z - nodes s) / (nodes w₀ - nodes s) *
            ∏ u ∈ (I.erase w₀).erase s, (z - nodes u) / (nodes w₀ - nodes u)) ^ t₀ =
          (z - nodes s) ^ t₀ *
            ((nodes w₀ - nodes s)⁻¹ *
              ∏ u ∈ (I.erase w₀).erase s, (z - nodes u) / (nodes w₀ - nodes u)) ^ t₀ := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hfac]
    ring
  rw [heq]
  exact iteratedDeriv_pow_sub_mul_eq_zero hQcont hk

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iteratedDeriv_hermiteCardinal_self (I : Finset ι) (nodes : ι → ℂ) {w₀ : ι}
    {t₀ t k : ℕ} (ht : t < t₀) (hk : k < t₀)
    (hsep : ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖) :
    iteratedDeriv k (hermiteCardinal I nodes w₀ t₀ t) (nodes w₀) =
      if k = t then (t.factorial : ℂ) else 0 := by
  have hshift := congrFun
    (iteratedDeriv_comp_const_add k (hermiteCardinal I nodes w₀ t₀ t) (nodes w₀)) 0
  rw [add_zero] at hshift
  rw [← hshift]
  let f : ℂ → ℂ := fun ζ ↦ lagrangePoly I nodes w₀ (nodes w₀ + ζ) ^ t₀
  let ψ : ℂ → ℂ := lagrangeInvPow I nodes w₀ t₀
  let T : ℂ → ℂ := fun ζ ↦ ∑ l ∈ range (t₀ - t), cardinalCoeff I nodes w₀ t₀ l * ζ ^ l
  have hf_diff : Differentiable ℂ f :=
    ((lagrangePoly_differentiable I nodes w₀).comp
      ((differentiable_const _).add differentiable_id)).pow t₀
  have hf_cont : ContDiffAt ℂ k f 0 :=
    (hf_diff.differentiableOn.contDiffOn isOpen_univ).contDiffAt Filter.univ_mem
  have hψ_diffOn : DifferentiableOn ℂ ψ (Metric.ball 0 2) :=
    lagrangeInvPow_differentiableOn I nodes w₀ t₀ hsep
  have hψ_cont (n : ℕ) : ContDiffAt ℂ n ψ 0 :=
    (hψ_diffOn.contDiffOn Metric.isOpen_ball).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  have hT_diff : Differentiable ℂ T :=
    differentiable_finset_sum _ _ fun l _ ↦ (differentiable_const _).mul (differentiable_id.pow l)
  have hT_cont (n : ℕ) : ContDiffAt ℂ n T 0 :=
    (hT_diff.differentiableOn.contDiffOn isOpen_univ).contDiffAt Filter.univ_mem
  have hT_deriv (m : ℕ) (hm : m < t₀ - t) :
      iteratedDeriv m (fun ζ ↦ T ζ - ψ ζ) 0 = 0 := by
    have hsub : iteratedDeriv m (fun ζ ↦ T ζ - ψ ζ) 0 =
        iteratedDeriv m T 0 - iteratedDeriv m ψ 0 :=
      iteratedDeriv_fun_sub (hT_cont m) (hψ_cont m)
    rw [hsub]
    have hTm : iteratedDeriv m T 0 = iteratedDeriv m ψ 0 := by
      dsimp [T]
      rw [iteratedDeriv_fun_sum fun l _ ↦
        (contDiff_const.mul (contDiff_id.pow l)).contDiffAt]
      rw [sum_eq_single m]
      · rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, ite_eq_left rfl]
        unfold cardinalCoeff
        have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        exact div_mul_cancel₀ _ hfac
      · intro l _ hne
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, ite_eq_right hne.symm,
          Nat.cast_zero, mul_zero]
      · intro hm'
        exact absurd (mem_range.mpr hm) hm'
    rw [hTm, sub_self]
  have hev : (fun ζ ↦ hermiteCardinal I nodes w₀ t₀ t (nodes w₀ + ζ) - ζ ^ t) =ᶠ[𝓝 (0 : ℂ)]
      (fun ζ ↦ f ζ * (ζ ^ t * (T ζ - ψ ζ))) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2))]
      with ζ hζ
    have hnorm : ‖ζ‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hne : lagrangePoly I nodes w₀ (nodes w₀ + ζ) ≠ 0 :=
      lagrangePoly_shift_ne_zero I nodes hsep hnorm
    have hfψ : f ζ * ψ ζ = 1 := by
      dsimp [f, ψ, lagrangeInvPow]
      rw [← mul_pow, mul_inv_cancel₀ hne, one_pow]
    unfold hermiteCardinal
    simp only [add_sub_cancel_left]
    calc
      f ζ * ζ ^ t * T ζ - ζ ^ t
          = f ζ * ζ ^ t * T ζ - (f ζ * ψ ζ) * ζ ^ t := by rw [hfψ, one_mul]
      _ = f ζ * (ζ ^ t * (T ζ - ψ ζ)) := by ring
  have hpow_cont (n : ℕ) : ContDiffAt ℂ n (fun ζ : ℂ ↦ ζ ^ t) 0 :=
    (contDiff_id.pow t).contDiffAt
  have hdiff_zero :
      iteratedDeriv k (fun ζ ↦ hermiteCardinal I nodes w₀ t₀ t (nodes w₀ + ζ) - ζ ^ t) 0 = 0 := by
    rw [hev.iteratedDeriv_eq k]
    have hprod_cont : ContDiffAt ℂ k (fun ζ ↦ ζ ^ t * (T ζ - ψ ζ)) 0 :=
      (hpow_cont k).mul ((hT_cont k).sub (hψ_cont k))
    rw [iteratedDeriv_fun_mul hf_cont hprod_cont]
    refine sum_eq_zero fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hmid : iteratedDeriv (k - i) (fun ζ ↦ ζ ^ t * (T ζ - ψ ζ)) 0 = 0 := by
      rw [iteratedDeriv_fun_mul (hpow_cont (k - i)) ((hT_cont (k - i)).sub (hψ_cont (k - i)))]
      refine sum_eq_zero fun j hj ↦ ?_
      have hjk : j ≤ k - i := Nat.lt_succ_iff.mp (mem_range.mp hj)
      by_cases hjt : j = t
      · subst hjt
        have hm : k - i - j < t₀ - j := by omega
        rw [hT_deriv (k - i - j) hm, mul_zero]
      · rw [iteratedDeriv_fun_pow_zero, ite_eq_right hjt, Nat.cast_zero, mul_zero, zero_mul]
    rw [hmid, mul_zero]
  have hH_cont : ContDiffAt ℂ k (fun ζ ↦ hermiteCardinal I nodes w₀ t₀ t (nodes w₀ + ζ)) 0 :=
    (((hermiteCardinal_differentiable I nodes w₀ t₀ t).comp
      ((differentiable_const _).add differentiable_id)).differentiableOn.contDiffOn
      isOpen_univ).contDiffAt Filter.univ_mem
  have hsub := iteratedDeriv_fun_sub hH_cont (hpow_cont k)
  rw [hdiff_zero] at hsub
  have heq : iteratedDeriv k (fun ζ ↦ hermiteCardinal I nodes w₀ t₀ t (nodes w₀ + ζ)) 0 =
      iteratedDeriv k (fun ζ : ℂ ↦ ζ ^ t) 0 := sub_eq_zero.mp hsub.symm
  rw [heq, iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iteratedDeriv_sub_hermiteInterpolant_eq_zero (I : Finset ι) (nodes : ι → ℂ)
    {R₁ : ℝ} {t₀ : ℕ}
    (hsep : ∀ w₀ ∈ I, ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖)
    (G : ℂ → ℂ) (hG : DiffContOnCl ℂ G (Metric.ball 0 R₁))
    {s : ι} (hs : s ∈ I) (hs_in : nodes s ∈ Metric.ball 0 R₁) {k : ℕ} (hk : k < t₀) :
    iteratedDeriv k (fun z ↦ G z - hermiteInterpolant I nodes t₀ G z) (nodes s) = 0 := by
  have hG_cont : ContDiffAt ℂ k G (nodes s) :=
    (hG.differentiableOn.contDiffOn Metric.isOpen_ball).contDiffAt
      (Metric.isOpen_ball.mem_nhds hs_in)
  have hH_cont : ContDiffAt ℂ k (hermiteInterpolant I nodes t₀ G) (nodes s) :=
    ((hermiteInterpolant_differentiable I nodes t₀ G).differentiableOn.contDiffOn
      isOpen_univ).contDiffAt Filter.univ_mem
  rw [iteratedDeriv_fun_sub hG_cont hH_cont]
  have hterm_cont (w₀ : ι) (t : ℕ) :
      ContDiffAt ℂ k
        (fun z ↦ (iteratedDeriv t G (nodes w₀) / (t.factorial : ℂ)) *
          hermiteCardinal I nodes w₀ t₀ t z) (nodes s) :=
    (((differentiable_const _).mul (hermiteCardinal_differentiable I nodes w₀ t₀
        t)).differentiableOn.contDiffOn
      isOpen_univ).contDiffAt Filter.univ_mem
  have hinner_cont (w₀ : ι) :
      ContDiffAt ℂ k
        (fun z ↦ ∑ t ∈ range t₀,
          (iteratedDeriv t G (nodes w₀) / (t.factorial : ℂ)) *
            hermiteCardinal I nodes w₀ t₀ t z) (nodes s) :=
    ((differentiable_finset_sum (range t₀) _ fun t _ ↦
      (differentiable_const _).mul (hermiteCardinal_differentiable I nodes w₀ t₀
          t)).differentiableOn.contDiffOn
      isOpen_univ).contDiffAt Filter.univ_mem
  have hH_val : iteratedDeriv k (hermiteInterpolant I nodes t₀ G) (nodes s) =
      iteratedDeriv k G (nodes s) := by
    unfold hermiteInterpolant
    rw [iteratedDeriv_fun_sum fun w₀ _ ↦ hinner_cont w₀]
    rw [sum_eq_single s]
    · rw [iteratedDeriv_fun_sum fun t _ ↦ hterm_cont s t]
      rw [sum_eq_single k]
      · rw [iteratedDeriv_const_mul_field,
          iteratedDeriv_hermiteCardinal_self I nodes hk hk (hsep s hs), ite_eq_left rfl]
        have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        exact div_mul_cancel₀ _ hfac
      · intro t ht hne
        simp [iteratedDeriv_const_mul_field,
          iteratedDeriv_hermiteCardinal_self I nodes (mem_range.mp ht) hk (hsep s hs),
          ite_eq_right hne.symm]
      · intro hk'
        exact absurd (mem_range.mpr hk) hk'
    · intro w₀ _ hne
      rw [iteratedDeriv_fun_sum fun t _ ↦ hterm_cont w₀ t]
      refine sum_eq_zero fun t _ ↦ ?_
      rw [iteratedDeriv_const_mul_field,
        iteratedDeriv_hermiteCardinal_ne I nodes hs hne.symm hk, mul_zero]
    · intro hs'
      exact absurd hs hs'
  rw [hH_val, sub_self]

end JetMatching

section DivisionAndMaxModulus

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma diffContOnCl_dslope_ball {f : ℂ → ℂ} {R₁ : ℝ} {a : ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball 0 R₁)) (ha : a ∈ Metric.ball 0 R₁) :
    DiffContOnCl ℂ (dslope f a) (Metric.ball 0 R₁) := by
  have hnhds : Metric.ball (0 : ℂ) R₁ ∈ 𝓝 a := Metric.isOpen_ball.mem_nhds ha
  have hcl_nhds : closure (Metric.ball (0 : ℂ) R₁) ∈ 𝓝 a :=
    Filter.mem_of_superset hnhds subset_closure
  refine ⟨(Complex.differentiableOn_dslope hnhds).mpr hf.differentiableOn, ?_⟩
  exact (continuousOn_dslope hcl_nhds).mpr
    ⟨hf.continuousOn, hf.differentiableOn.differentiableAt hnhds⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma factor_out_single_node {f : ℂ → ℂ} {R₁ : ℝ} {a : ℂ} (t₀ : ℕ)
    (hf : DiffContOnCl ℂ f (Metric.ball 0 R₁)) (ha : a ∈ Metric.ball 0 R₁)
    (hzero : ∀ k < t₀, iteratedDeriv k f a = 0) :
    ∃ q : ℂ → ℂ, DiffContOnCl ℂ q (Metric.ball 0 R₁) ∧ ∀ z, f z = (z - a) ^ t₀ * q z := by
  induction t₀ with
  | zero =>
    exact ⟨f, hf, fun z ↦ by simp⟩
  | succ n ih =>
    obtain ⟨q, hq, hfq⟩ := ih (fun k hk ↦ hzero k (Nat.lt_succ_of_lt hk))
    have hq_cont : ContDiffAt ℂ n q a :=
      (hq.differentiableOn.contDiffOn Metric.isOpen_ball).contDiffAt
        (Metric.isOpen_ball.mem_nhds ha)
    have hqa : q a = 0 := by
      have hn : iteratedDeriv n f a = 0 := hzero n (Nat.lt_succ_self n)
      have heq : f = fun z ↦ (z - a) ^ n * q z := funext hfq
      rw [heq, iteratedDeriv_pow_sub_mul_self hq_cont] at hn
      exact (mul_eq_zero.mp hn).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    refine ⟨dslope q a, diffContOnCl_dslope_ball hq ha, fun z ↦ ?_⟩
    have hd : (z - a) * dslope q a z = q z := by
      simpa [smul_eq_mul, hqa] using sub_smul_dslope q a z
    rw [hfq z, pow_succ, mul_assoc, hd]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iteratedDeriv_eq_zero_of_mul_pow_ne {m : ℕ} {a b : ℂ} {g : ℂ → ℂ}
    (hne : b ≠ a) {n : ℕ}
    (hg : ∀ k < n, ContDiffAt ℂ k g b)
    (hzero : ∀ k < n, iteratedDeriv k (fun z : ℂ ↦ (z - a) ^ m * g z) b = 0) :
    ∀ k < n, iteratedDeriv k g b = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hp : ContDiffAt ℂ k (fun z : ℂ ↦ (z - a) ^ m) b :=
      ((contDiff_id.sub contDiff_const).pow m).contDiffAt
    have h0 := hzero k hk
    rw [iteratedDeriv_fun_mul hp (hg k hk)] at h0
    rw [sum_eq_single 0] at h0
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
        Nat.sub_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero m (sub_ne_zero.mpr hne))
    · intro i hi hi0
      have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hlt : k - i < k := Nat.sub_lt_self (Nat.pos_of_ne_zero hi0) hik
      rw [ih (k - i) hlt (hlt.trans hk), mul_zero]
    · intro h0'
      exact absurd (mem_range.mpr (Nat.succ_pos k)) h0'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma factor_out_nodes {ι : Type*} (S : Finset ι) (nodes : ι → ℂ)
    {R₁ : ℝ} (t₀ : ℕ) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball 0 R₁))
    (hin : ∀ s ∈ S, nodes s ∈ Metric.ball 0 R₁)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, nodes a = nodes b → a = b)
    (hzero : ∀ s ∈ S, ∀ k < t₀, iteratedDeriv k f (nodes s) = 0) :
    ∃ Q : ℂ → ℂ, DiffContOnCl ℂ Q (Metric.ball 0 R₁) ∧
      ∀ z, f z = (∏ s ∈ S, (z - nodes s) ^ t₀) * Q z := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨f, hf, fun z ↦ by simp⟩
  | insert a S ha ih =>
    obtain ⟨q, hq, hfq⟩ := factor_out_single_node t₀ hf (hin a (mem_insert_self a S))
      (hzero a (mem_insert_self a S))
    have hq_zero (s : ι) (hs : s ∈ S) : ∀ k < t₀, iteratedDeriv k q (nodes s) = 0 := by
      have hne : nodes s ≠ nodes a := by
        intro heq
        exact ha (hinj s (mem_insert_of_mem hs) a (mem_insert_self a S) heq ▸ hs)
      have hqs_in : nodes s ∈ Metric.ball 0 R₁ := hin s (mem_insert_of_mem hs)
      refine iteratedDeriv_eq_zero_of_mul_pow_ne (m := t₀) hne
        (fun k _ ↦ (hq.differentiableOn.contDiffOn Metric.isOpen_ball).contDiffAt
          (Metric.isOpen_ball.mem_nhds hqs_in))
        (fun k hk ↦ ?_)
      have heq : (fun z ↦ (z - nodes a) ^ t₀ * q z) = f := (funext hfq).symm
      rw [heq]
      exact hzero s (mem_insert_of_mem hs) k hk
    obtain ⟨Q, hQ, hqQ⟩ := ih hq
      (fun s hs ↦ hin s (mem_insert_of_mem hs))
      (fun x hx y hy ↦ hinj x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
      hq_zero
    refine ⟨Q, hQ, fun z ↦ ?_⟩
    rw [prod_insert ha, mul_assoc, ← hqQ z, hfq z]




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disk_interpolation_bound {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (nodes : ι → ℂ) (rstar R₀ R₁ Lstar S₁ S₂ M₁ J₀ : ℝ) (t₀ : ℕ)
    (hN : 2 ≤ I.card) (hr : 0 ≤ rstar)
    (hR₀ : rstar + 1 ≤ R₀) (hR₁ : R₀ < R₁) (hJ₀ : 0 ≤ J₀)
    (hinDisk : ∀ s ∈ I, ‖nodes s‖ ≤ rstar)
    (hsep : ∀ w₀ ∈ I, ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖)
    (hL : ∀ w₀ ∈ I, Lstar ≤ ∑ s ∈ I.erase w₀, Real.log ‖nodes w₀ - nodes s‖)
    (hS₁ : ∀ w₀ ∈ I, ∑ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖⁻¹ ≤ S₁ / 2)
    (hS₂ : ∀ w₀ ∈ I, ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹) ^ 2 ≤ S₂ / 4)
    (G : ℂ → ℂ) (hG : DiffContOnCl ℂ G (Metric.ball 0 R₁))
    (hOuter : ∀ z : ℂ, ‖z‖ = R₁ → ‖G z‖ ≤ M₁)
    (hJets : ∀ s ∈ I, ∀ l < t₀, ‖iteratedDeriv l G (nodes s) / (l.factorial : ℂ)‖ ≤ J₀) :
    ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ‖G z‖ ≤ Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * M₁ +
        diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ * J₀ := by
  have hI : I.Nonempty := card_pos.mp (by omega)
  have hR₀pos : 0 < R₀ := by linarith
  have hR₁pos : 0 < R₁ := hR₀pos.trans hR₁
  have hRr₀ : 1 ≤ R₀ + rstar := by linarith
  have hRr₁ : 1 ≤ R₁ + rstar := by linarith
  have hin_ball (s : ι) (hs : s ∈ I) : nodes s ∈ Metric.ball (0 : ℂ) R₁ := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hinDisk s hs]
  have hinj (a : ι) (ha : a ∈ I) (b : ι) (hb : b ∈ I) (heq : nodes a = nodes b) : a = b := by
    by_contra hne
    have h2 := hsep a ha b (mem_erase.mpr ⟨Ne.symm hne, hb⟩)
    rw [heq, sub_self, norm_zero] at h2
    linarith
  let H : ℂ → ℂ := hermiteInterpolant I nodes t₀ G
  have hH_diff : Differentiable ℂ H := hermiteInterpolant_differentiable I nodes t₀ G
  have hsub_diff : DiffContOnCl ℂ (fun z ↦ G z - H z) (Metric.ball 0 R₁) :=
    hG.sub hH_diff.diffContOnCl
  have hsub_zero (s : ι) (hs : s ∈ I) (k : ℕ) (hk : k < t₀) :
      iteratedDeriv k (fun z ↦ G z - H z) (nodes s) = 0 :=
    iteratedDeriv_sub_hermiteInterpolant_eq_zero I nodes hsep G hG hs (hin_ball s hs) hk
  obtain ⟨Q, hQ, hGQ⟩ := factor_out_nodes I nodes t₀ hsub_diff hin_ball hinj hsub_zero
  let D : ℂ → ℂ := fun z ↦ ∏ s ∈ I, (((R₁ : ℂ) ^ 2 - conj (nodes s) * z) / (R₁ : ℂ)) ^ t₀
  have hD_diff : Differentiable ℂ D :=
    differentiable_finset_prod I _ fun s _ ↦
      (((differentiable_const _).sub ((differentiable_const _).mul differentiable_id)).div_const
          _).pow t₀
  let Φ : ℂ → ℂ := fun z ↦ Q z * D z
  have hΦ_diff : DiffContOnCl ℂ Φ (Metric.ball 0 R₁) :=
    ⟨hQ.differentiableOn.mul hD_diff.differentiableOn,
      hQ.continuousOn.mul hD_diff.continuous.continuousOn⟩
  have hBΦ (z : ℂ) (hz : ‖z‖ ≤ R₁) :
      G z - H z = blaschkeProd I nodes R₁ z ^ t₀ * Φ z := by
    rw [hGQ z]
    dsimp [Φ, D]
    unfold blaschkeProd blaschkeFactor
    rw [← prod_pow, mul_comm (Q z), ← mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun s hs ↦ ?_
    have hden_ne : (R₁ : ℂ) ^ 2 - conj (nodes s) * z ≠ 0 :=
      blaschkeDenom_ne_zero hR₁pos (by linarith [hinDisk s hs]) hz
    have hden_ne' : (R₁ : ℂ) ^ 2 - z * conj (nodes s) ≠ 0 := by
      simpa only [mul_comm] using hden_ne
    have hR₁c : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁pos.ne'
    rw [← mul_pow]
    congr 1
    field_simp [hden_ne, hden_ne', hR₁c]
  let MH0 := (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
    Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₀ + S₁ / 2 + S₂ / 4)) * J₀
  let MH1 := (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
    Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₁ + S₁ / 2 + S₂ / 4)) * J₀
  have hΦ_frontier (z : ℂ) (hz : z ∈ frontier (Metric.ball (0 : ℂ) R₁)) :
      ‖Φ z‖ ≤ M₁ + MH1 := by
    rw [frontier_ball (0 : ℂ) hR₁pos.ne', Metric.mem_sphere, dist_zero_right] at hz
    have hB1 : ‖blaschkeProd I nodes R₁ z‖ = 1 :=
      norm_blaschkeProd_eq_one I nodes hR₁pos (fun s hs ↦ by linarith [hinDisk s hs]) hz
    have hEq := hBΦ z hz.le
    have hnorm : ‖G z - H z‖ = ‖Φ z‖ := by
      rw [hEq, norm_mul, norm_pow, hB1, one_pow, one_mul]
    rw [← hnorm]
    exact (norm_sub_le _ _).trans
      (add_le_add (hOuter z hz)
        (norm_hermiteInterpolant_le I nodes hN hr hR₁pos hRr₁ hJ₀ hinDisk hsep hL hS₁ hS₂ G
            hJets hz))
  have hΦ_ball (z : ℂ) (hz : ‖z‖ ≤ R₁) : ‖Φ z‖ ≤ M₁ + MH1 := by
    have hcl : z ∈ closure (Metric.ball (0 : ℂ) R₁) := by
      rw [closure_ball (0 : ℂ) hR₁pos.ne', Metric.mem_closedBall, dist_zero_right]
      exact hz
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hΦ_diff
        hΦ_frontier hcl
  have hG_sphere0 (z : ℂ) (hz : z ∈ frontier (Metric.ball (0 : ℂ) R₀)) :
      ‖G z‖ ≤ Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * M₁ +
        diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ * J₀ := by
    rw [frontier_ball (0 : ℂ) hR₀pos.ne', Metric.mem_sphere, dist_zero_right] at hz
    have hB0 : ‖blaschkeProd I nodes R₁ z‖ ≤ Real.exp (-diskGain I nodes rstar R₀ R₁) :=
      norm_blaschkeProd_le_exp_neg_gain I nodes hI hr (by linarith) hR₁ hinDisk hz
    have hB0pow : ‖blaschkeProd I nodes R₁ z‖ ^ t₀ ≤
        Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) := by
      calc
        ‖blaschkeProd I nodes R₁ z‖ ^ t₀
            ≤ Real.exp (-diskGain I nodes rstar R₀ R₁) ^ t₀ :=
              pow_le_pow_left₀ (norm_nonneg _) hB0 t₀
        _ = Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) := by
              rw [← Real.exp_nat_mul, mul_comm]
    have hH0 : ‖H z‖ ≤ MH0 :=
      norm_hermiteInterpolant_le I nodes hN hr hR₀pos hRr₀ hJ₀ hinDisk hsep hL hS₁ hS₂ G hJets hz
    have hΦ0 : ‖Φ z‖ ≤ M₁ + MH1 := hΦ_ball z (hz.le.trans hR₁.le)
    have hG_split : ‖G z‖ ≤ ‖G z - H z‖ + ‖H z‖ := by
      simpa using norm_add_le (G z - H z) (H z)
    have hdiff_le : ‖G z - H z‖ ≤ Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * (M₁ + MH1) := by
      rw [hBΦ z (hz.le.trans hR₁.le), norm_mul, norm_pow]
      exact mul_le_mul hB0pow hΦ0 (norm_nonneg _) (Real.exp_pos _).le
    have hM0_half :
        MH0 ≤ (diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ / 2) * J₀ := by
      dsimp [MH0, diskG0]
      have hmax : diskCardX I nodes rstar Lstar R₀ ≤
          max (diskCardX I nodes rstar Lstar R₀)
            (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) :=
        le_max_left _ _
      have hexp :
          Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₀ + S₁ / 2 + S₂ / 4)) ≤
            Real.exp ((t₀ : ℝ) *
              (max (diskCardX I nodes rstar Lstar R₀)
                  (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                S₁ / 2 + S₂ / 4)) := by
        apply Real.exp_le_exp.mpr
        gcongr
      calc
        (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
            Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₀ + S₁ / 2 + S₂ / 4)) * J₀
            ≤ (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
                Real.exp ((t₀ : ℝ) *
                  (max (diskCardX I nodes rstar Lstar R₀)
                      (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                    S₁ / 2 + S₂ / 4)) * J₀ := by gcongr
        _ = (2 * (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
              Real.exp ((t₀ : ℝ) *
                (max (diskCardX I nodes rstar Lstar R₀)
                    (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                  S₁ / 2 + S₂ / 4)) / 2) * J₀ := by ring
    have hM1_half :
        Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * MH1 ≤
          (diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ / 2) * J₀ := by
      dsimp [MH1, diskG0]
      have hcombine :
          Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) *
              Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₁ + S₁ / 2 + S₂ / 4)) =
            Real.exp ((t₀ : ℝ) *
              ((diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                S₁ / 2 + S₂ / 4)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hmax : diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁ ≤
          max (diskCardX I nodes rstar Lstar R₀)
            (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) :=
        le_max_right _ _
      have hexp :
          Real.exp ((t₀ : ℝ) *
              ((diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                S₁ / 2 + S₂ / 4)) ≤
            Real.exp ((t₀ : ℝ) *
              (max (diskCardX I nodes rstar Lstar R₀)
                  (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                S₁ / 2 + S₂ / 4)) := by
        apply Real.exp_le_exp.mpr
        gcongr
      calc
        Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) *
            ((I.card : ℝ) * (t₀ : ℝ) ^ 2 *
              Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₁ + S₁ / 2 + S₂ / 4)) * J₀)
            = (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
                (Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) *
                  Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₁ + S₁ / 2 + S₂ / 4))) *
                      J₀ := by
              ring
        _ = (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
              Real.exp ((t₀ : ℝ) *
                ((diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                  S₁ / 2 + S₂ / 4)) * J₀ := by rw [hcombine]
        _ ≤ (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
              Real.exp ((t₀ : ℝ) *
                (max (diskCardX I nodes rstar Lstar R₀)
                    (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                  S₁ / 2 + S₂ / 4)) * J₀ := by gcongr
        _ = (2 * (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
              Real.exp ((t₀ : ℝ) *
                (max (diskCardX I nodes rstar Lstar R₀)
                    (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                  S₁ / 2 + S₂ / 4)) / 2) * J₀ := by ring
    linarith [mul_add (Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀)) M₁ MH1]
  have hG_ball0 : DiffContOnCl ℂ G (Metric.ball 0 R₀) := by
    refine ⟨hG.differentiableOn.mono (Metric.ball_subset_ball hR₁.le), ?_⟩
    rw [closure_ball (0 : ℂ) hR₀pos.ne']
    exact hG.continuousOn.mono
      ((Metric.closedBall_subset_ball hR₁).trans subset_closure)
  intro z hz
  have hcl : z ∈ closure (Metric.ball (0 : ℂ) R₀) := by
    rw [closure_ball (0 : ℂ) hR₀pos.ne', Metric.mem_closedBall, dist_zero_right]
    exact hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le
    Metric.isBounded_ball hG_ball0 hG_sphere0 hcl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disk_interpolation_of_sorted_dists {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (nodes : ι → ℂ) (ω rstar R₀ R₁ M₁ J₀ : ℝ) (t₀ : ℕ)
    (d : Fin (I.card - 1) → ℝ)
    (hN : 2 ≤ I.card) (hω : 2 ≤ ω) (hr : 0 ≤ rstar)
    (hR₀ : rstar + 1 ≤ R₀) (hR₁ : R₀ < R₁) (hJ₀ : 0 ≤ J₀)
    (hd : ∀ i, 1 ≤ d i)
    (hinDisk : ∀ s ∈ I, ‖nodes s‖ ≤ rstar)
    (hmatch : ∀ w₀ ∈ I, ∃ e : {s // s ∈ I.erase w₀} ≃ Fin (I.card - 1),
      ∀ s : {s // s ∈ I.erase w₀}, ω * d (e s) ≤ ‖nodes w₀ - nodes s.val‖)
    (G : ℂ → ℂ) (hG : DiffContOnCl ℂ G (Metric.ball 0 R₁))
    (hOuter : ∀ z : ℂ, ‖z‖ = R₁ → ‖G z‖ ≤ M₁)
    (hJets : ∀ s ∈ I, ∀ l < t₀, ‖iteratedDeriv l G (nodes s) / (l.factorial : ℂ)‖ ≤ J₀) :
    let Lstar := ((I.card : ℝ) - 1) * Real.log ω + ∑ i, Real.log (d i)
    let S₁ := ∑ i, (d i)⁻¹
    let S₂ := ∑ i, ((d i)⁻¹) ^ 2
    ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ‖G z‖ ≤ Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * M₁ +
        diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ * J₀ := by
  intro Lstar S₁ S₂
  have hωpos : 0 < ω := by linarith
  have hsep (w₀ : ι) (hw₀ : w₀ ∈ I) (s : ι) (hs : s ∈ I.erase w₀) :
      2 ≤ ‖nodes w₀ - nodes s‖ := by
    obtain ⟨e, he⟩ := hmatch w₀ hw₀
    have h1 : 1 ≤ d (e ⟨s, hs⟩) := hd _
    have h2 : 2 ≤ ω * d (e ⟨s, hs⟩) := by nlinarith
    exact h2.trans (he ⟨s, hs⟩)
  have hL (w₀ : ι) (hw₀ : w₀ ∈ I) :
      Lstar ≤ ∑ s ∈ I.erase w₀, Real.log ‖nodes w₀ - nodes s‖ := by
    obtain ⟨e, he⟩ := hmatch w₀ hw₀
    have hsum_eq :
        ∑ s ∈ I.erase w₀, Real.log ‖nodes w₀ - nodes s‖ =
          ∑ s : {s // s ∈ I.erase w₀}, Real.log ‖nodes w₀ - nodes s.val‖ :=
      (sum_attach (I.erase w₀) (fun s ↦ Real.log ‖nodes w₀ - nodes s‖)).symm
    rw [hsum_eq]
    have hlog_le (s : {s // s ∈ I.erase w₀}) :
        Real.log ω + Real.log (d (e s)) ≤ Real.log ‖nodes w₀ - nodes s.val‖ := by
      have hdpos : 0 < d (e s) := zero_lt_one.trans_le (hd _)
      rw [← Real.log_mul hωpos.ne' hdpos.ne']
      exact Real.log_le_log (mul_pos hωpos hdpos) (he s)
    calc
      Lstar = ∑ i : Fin (I.card - 1), (Real.log ω + Real.log (d i)) := by
            dsimp [Lstar]
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_sub (by omega : 1 ≤ I.card), Nat.cast_one]
      _ = ∑ s : {s // s ∈ I.erase w₀}, (Real.log ω + Real.log (d (e s))) :=
            (Equiv.sum_comp e (fun i ↦ Real.log ω + Real.log (d i))).symm
      _ ≤ ∑ s : {s // s ∈ I.erase w₀}, Real.log ‖nodes w₀ - nodes s.val‖ :=
            sum_le_sum fun s _ ↦ hlog_le s
  have hS₁ (w₀ : ι) (hw₀ : w₀ ∈ I) :
      ∑ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖⁻¹ ≤ S₁ / 2 := by
    obtain ⟨e, he⟩ := hmatch w₀ hw₀
    rw [← sum_attach (I.erase w₀) (fun s ↦ ‖nodes w₀ - nodes s‖⁻¹)]
    have hterm (s : {s // s ∈ I.erase w₀}) :
        ‖nodes w₀ - nodes s.val‖⁻¹ ≤ (d (e s))⁻¹ / 2 := by
      have hdpos : 0 < d (e s) := zero_lt_one.trans_le (hd _)
      have h2d : 2 * d (e s) ≤ ‖nodes w₀ - nodes s.val‖ :=
        (mul_le_mul_of_nonneg_right hω hdpos.le).trans (he s)
      calc
        ‖nodes w₀ - nodes s.val‖⁻¹ ≤ (2 * d (e s))⁻¹ :=
          inv_anti₀ (by positivity) h2d
        _ = (d (e s))⁻¹ / 2 := by rw [mul_inv, div_eq_mul_inv, mul_comm]
    calc
      ∑ s : {s // s ∈ I.erase w₀}, ‖nodes w₀ - nodes s.val‖⁻¹
          ≤ ∑ s : {s // s ∈ I.erase w₀}, (d (e s))⁻¹ / 2 := sum_le_sum fun s _ ↦ hterm s
      _ = ∑ i : Fin (I.card - 1), (d i)⁻¹ / 2 :=
            Equiv.sum_comp e (fun i ↦ (d i)⁻¹ / 2)
      _ = S₁ / 2 := by dsimp [S₁]; rw [sum_div]
  have hS₂ (w₀ : ι) (hw₀ : w₀ ∈ I) :
      ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹) ^ 2 ≤ S₂ / 4 := by
    obtain ⟨e, he⟩ := hmatch w₀ hw₀
    rw [← sum_attach (I.erase w₀) (fun s ↦ (‖nodes w₀ - nodes s‖⁻¹) ^ 2)]
    have hterm (s : {s // s ∈ I.erase w₀}) :
        (‖nodes w₀ - nodes s.val‖⁻¹) ^ 2 ≤ ((d (e s))⁻¹) ^ 2 / 4 := by
      have hdpos : 0 < d (e s) := zero_lt_one.trans_le (hd _)
      have h2d : 2 * d (e s) ≤ ‖nodes w₀ - nodes s.val‖ :=
        (mul_le_mul_of_nonneg_right hω hdpos.le).trans (he s)
      have hinv : ‖nodes w₀ - nodes s.val‖⁻¹ ≤ (d (e s))⁻¹ / 2 := by
        calc
          ‖nodes w₀ - nodes s.val‖⁻¹ ≤ (2 * d (e s))⁻¹ := inv_anti₀ (by positivity) h2d
          _ = (d (e s))⁻¹ / 2 := by rw [mul_inv, div_eq_mul_inv, mul_comm]
      calc
        (‖nodes w₀ - nodes s.val‖⁻¹) ^ 2 ≤ ((d (e s))⁻¹ / 2) ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv 2
        _ = ((d (e s))⁻¹) ^ 2 / 4 := by ring
    calc
      ∑ s : {s // s ∈ I.erase w₀}, (‖nodes w₀ - nodes s.val‖⁻¹) ^ 2
          ≤ ∑ s : {s // s ∈ I.erase w₀}, ((d (e s))⁻¹) ^ 2 / 4 := sum_le_sum fun s _ ↦ hterm s
      _ = ∑ i : Fin (I.card - 1), ((d i)⁻¹) ^ 2 / 4 :=
            Equiv.sum_comp e (fun i ↦ ((d i)⁻¹) ^ 2 / 4)
      _ = S₂ / 4 := by dsimp [S₂]; rw [sum_div]
  exact disk_interpolation_bound I nodes rstar R₀ R₁ Lstar S₁ S₂ M₁ J₀ t₀
    hN hr hR₀ hR₁ hJ₀ hinDisk hsep hL hS₁ hS₂ G hG hOuter hJets

end DivisionAndMaxModulus

end GammaMeasure

end
end

-- 来源单元：GammaDiskNodes
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Complex Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ordinate (hex : Bool) (n : ℤ) : ℤ := if hex then 3*n+1 else 6*n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def diskEnergy (hex : Bool) (s n : ℤ) : ℤ :=
  9*s^2 + (if hex then 3 else 1)*ordinate hex n^2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nodeScale (hex : Bool) : ℝ := if hex then Real.sqrt 3 else 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def columnNode (hex : Bool) (ω : ℝ) (i : ℤ × ℤ) : ℂ :=
  ⟨ω*(3*i.1)/6, ω*(nodeScale hex)*(ordinate hex i.2)/6⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def diskColumns (hex : Bool) (M W : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(W:ℤ)) W) ×ˢ (Icc (-(↑(M/2):ℤ)) (M/2:ℕ))).filter
    (fun i => (i.1 + (if hex then i.2 else 0)) % 2 = 1 ∧ diskEnergy hex i.1 i.2 ≤ 9*(W:ℤ)^2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem column_node_norm_sq (hex : Bool) (ω : ℝ) (i : ℤ × ℤ) :
    ‖columnNode hex ω i‖^2 = ω^2*(diskEnergy hex i.1 i.2:ℝ)/36 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  cases hex <;> simp [columnNode, diskEnergy, nodeScale, ordinate] <;>
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem column_node_in_disk (hex : Bool) {ω : ℝ} (hω : 0 ≤ ω) {i : ℤ × ℤ} {M W : ℕ}
    (hi : i ∈ diskColumns hex M W) : ‖columnNode hex ω i‖ ≤ ω*W/2 := by
  have bound : (diskEnergy hex i.1 i.2:ℝ) ≤ 9*(W:ℝ)^2 := by
    exact_mod_cast (mem_filter.mp hi).2.2
  have sq := column_node_norm_sq hex ω i
  nlinarith [mul_le_mul_of_nonneg_left bound (sq_nonneg ω),
    show 0 ≤ ω*(W:ℝ)/2 by positivity]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_column_translate (m n : ℤ) :
    columnNode false CM.varpi (2*m+1,n) =
      CM.lemniscatic.ω₁/2 + (m*CM.lemniscatic.ω₁+n*CM.lemniscatic.ω₂) := by
  apply Complex.ext <;>
    simp [columnNode,ordinate,nodeScale,CM.lemniscatic,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im] <;> ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_column_translate (m n : ℤ) :
    columnNode true CM.omegaRho (2*m-n+1,n) =
      CM.hexNode + (m*CM.equianharmonic.ω₁+n*CM.equianharmonic.ω₂) := by
  apply Complex.ext <;>
    simp [columnNode,ordinate,nodeScale,CM.hexNode,CM.equianharmonic,CM.rho,CM.r3,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem column_translate_exists (hex : Bool) {M W : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ diskColumns hex M W) :
    ∃ m : ℤ, i.1 = 2*m-(if hex then i.2 else 0)+1 := by
  have parity := (mem_filter.mp hi).2.1
  refine ⟨(i.1+(if hex then i.2 else 0))/2,?_⟩
  omega



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lattice_step (hex : Bool) (j n : ℤ) (hne : j ≠ 0 ∨ n ≠ 0) :
    1 ≤ j^2 + n^2 - (if hex then j*n else 0) := by
  have pos : 0 < j^2+n^2 := by
    rcases hne with hj|hn
    · nlinarith [sq_pos_of_ne_zero hj,sq_nonneg n]
    · nlinarith [sq_pos_of_ne_zero hn,sq_nonneg j]
  cases hex
  · simp only [Bool.false_eq_true,ite_false,sub_zero]; omega
  · change 0 < j^2+n^2-j*n
    nlinarith [sq_nonneg (j-n)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem column_separation (hex : Bool) {M W : ℕ} {i j : ℤ × ℤ} {ω : ℝ}
    (hi : i ∈ diskColumns hex M W) (hj : j ∈ diskColumns hex M W) (hne : i ≠ j) :
    ω ≤ ‖columnNode hex ω i-columnNode hex ω j‖ := by
  obtain ⟨m,hm⟩ := column_translate_exists hex hi
  obtain ⟨n,hn⟩ := column_translate_exists hex hj
  have different : m-n ≠ 0 ∨ i.2-j.2 ≠ 0 := by
    by_contra! eqn
    apply hne
    apply Prod.ext
    · rw [hm,hn,sub_eq_zero.mp eqn.1,sub_eq_zero.mp eqn.2]
    · exact sub_eq_zero.mp eqn.2
  have bound := lattice_step hex (m-n) (i.2-j.2) different
  let normForm := (m-n)^2+(i.2-j.2)^2-(if hex then (m-n)*(i.2-j.2) else 0)
  have eqsq : ‖columnNode hex ω i-columnNode hex ω j‖^2 = ω^2*(normForm:ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    cases hex <;> simp_all only [Bool.false_eq_true,ite_false,ite_true,normForm,columnNode,
      ordinate,nodeScale,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_one,
      Int.cast_zero,Int.cast_ofNat]
    · ring
    · ring_nf
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      ring
  have h : (1:ℝ) ≤ normForm := by exact_mod_cast bound
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ω),norm_nonneg (columnNode hex ω
      i-columnNode hex ω j)]




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disk_has_row (hex : Bool) {M W : ℕ} (odd : M % 2 = 1) (size : 3 ≤ M)
    (width : M ≤ W) (n : ℤ) (lo : -(↑(M / 2) : ℤ) ≤ n) (hi : n ≤ (M / 2 : ℕ)) :
    ∃ s : ℤ, (s,n) ∈ diskColumns hex M W := by
  let k : ℤ := (M/2 : ℕ)
  have splitM : (M:ℤ) = 2*k+1 := by unfold k; omega
  have wk : 2*k+1 ≤ (W:ℤ) := by omega
  have wk2 : (2*k+1)^2 ≤ (W:ℤ)^2 := by
    apply (sq_le_sq₀ (by omega) (by omega)).mpr wk
  have bounds : -k ≤ n ∧ n ≤ k := ⟨lo,hi⟩
  have s : n^2 ≤ k^2 := by
    nlinarith [mul_nonneg (by omega : 0 ≤ k-n) (by omega : 0 ≤ k+n)]
  cases hex
  · refine ⟨1,?_⟩
    simp only [diskColumns,mem_filter,mem_product,mem_Icc,diskEnergy,ordinate,ite_false,
      Bool.false_eq_true]
    refine ⟨⟨⟨by omega,by omega⟩,lo,hi⟩,by norm_num,?_⟩
    nlinarith
  · let u : ℤ := (1-n) % 2
    have hu : u = 0 ∨ u = 1 := by dsimp [u]; omega
    refine ⟨u,?_⟩
    simp only [diskColumns,mem_filter,mem_product,mem_Icc,diskEnergy,ordinate,ite_true]
    refine ⟨⟨⟨by omega,by omega⟩,lo,hi⟩,by dsimp [u]; omega,?_⟩
    rcases hu with h|h <;> rw [h] <;> nlinarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matrix_rows (M : ℕ) : Function.Injective (fun r : Fin M => (r.val:ℤ)-(M/2:ℕ)) := by
  intro r s h
  apply Fin.ext
  change (r.val:ℤ) - (M/2:ℕ) = (s.val:ℤ) - (M/2:ℕ) at h
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem column_reflection (hex : Bool) {i : ℤ × ℤ} {M W : ℕ}
    (hi : i ∈ diskColumns hex M W) : (-i.1,i.2) ∈ diskColumns hex M W := by
  simp only [diskColumns,mem_filter,mem_product,mem_Icc] at hi ⊢
  obtain ⟨⟨⟨lo,up⟩,rows⟩,par,energy⟩ := hi
  refine ⟨⟨⟨by omega,by omega⟩,rows⟩,by omega,?_⟩
  simpa only [diskEnergy,neg_sq] using energy

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem column_horizontal_sum (hex : Bool) (M W : ℕ) :
    ∑ i ∈ diskColumns hex M W, i.1 = 0 := by
  let I := diskColumns hex M W
  let f (i : ℤ × ℤ) : ℤ × ℤ := (-i.1,i.2)
  have refl (i : ℤ × ℤ) : f (f i) = i := by simp [f]
  have eqn : ∑ i ∈ I, i.1 = ∑ i ∈ I, -i.1 := by
    apply Finset.sum_nbij' f f
    · exact fun _ => column_reflection hex
    · exact fun _ => column_reflection hex
    · exact fun i _ => refl i
    · exact fun i _ => refl i
    · intro i _; simp [f]
  rw [Finset.sum_neg_distrib] at eqn
  change ∑ i ∈ I, i.1 = 0
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem column_first_moment (hex : Bool) {ω : ℝ} (hω : 0 ≤ ω) (M W : ℕ) :
    let I := diskColumns hex M W
    diskMu1 I (columnNode hex ω) = ω*nodeScale hex*
      |((∑ i ∈ I, ordinate hex i.2 : ℤ):ℝ)|/(6*I.card) := by
  intro I
  have horiz : ∑ i ∈ I, (i.1:ℝ) = 0 := by exact_mod_cast column_horizontal_sum hex M W
  let v := ∑ i ∈ I, ordinate hex i.2
  have z : ∑ i ∈ I, columnNode hex ω i = (ω*nodeScale hex*v/6:ℝ)*Complex.I := by
    apply Complex.ext
    · rw [Complex.re_sum]
      simp only [columnNode,Complex.mul_re,Complex.ofReal_re,Complex.I_re,
        Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_zero]
      rw [← Finset.sum_div,← Finset.mul_sum,← Finset.mul_sum,horiz]
      ring
    · rw [Complex.im_sum]
      simp only [columnNode,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
        Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero]
      simp [v,Finset.sum_div,Finset.mul_sum]
  have hscale : 0 ≤ nodeScale hex := by cases hex <;> simp [nodeScale]
  unfold diskMu1
  rw [z,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,
    abs_of_nonneg (mul_nonneg hω hscale),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
  ring



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem column_second_moment (hex : Bool) (ω : ℝ) (I : Finset (ℤ × ℤ)) :
    diskMu2 I (columnNode hex ω) =
      ω^2 * ((∑ i ∈ I, diskEnergy hex i.1 i.2 : ℤ):ℝ)/(36*I.card) := by
  unfold diskMu2
  simp_rw [column_node_norm_sq]
  push_cast
  rw [← Finset.sum_div, ← Finset.mul_sum]
  ring

end GammaMeasure

end
end

-- 来源单元：GammaUniformDisk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Finset Real

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem row_interval (k : ℕ) :
    (Finset.Icc (-(k : ℤ)) k).card = 2 * k + 1 := by rw [Int.card_Icc]; omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem strip_disk_upper (hex : Bool) (k W : ℕ) :
    (diskColumns hex (2 * k + 1) W).card ≤ (2 * k + 1) * (W + 1) := by
  let J := (Finset.Icc (0 : ℤ) W) ×ˢ (Finset.Icc (-(k : ℤ)) k)
  let f (i : ℤ × ℤ) := ((i.1 + W) / 2, i.2)
  have block (i : ℤ × ℤ) (hi : i ∈ diskColumns hex (2 * k + 1) W) :
      -(W : ℤ) ≤ i.1 ∧ i.1 ≤ W ∧ - (k : ℤ) ≤ i.2 ∧ i.2 ≤ k ∧
        (i.1 + (if hex then i.2 else 0)) % 2 = 1 := by
    rcases mem_filter.mp hi with ⟨h, he, _⟩
    rcases mem_product.mp h with ⟨hx, hy⟩
    rw [mem_Icc] at hx hy
    simpa [show (2 * k + 1) / 2 = k by omega] using
      And.intro hx.1 (And.intro hx.2 (And.intro hy.1 (And.intro hy.2 he)))
  have maps : Set.MapsTo f (diskColumns hex (2 * k + 1) W) J := by
    intro i hi
    obtain ⟨a,b,c,d,_⟩ := block i hi
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩,
      mem_Icc.mpr ⟨c,d⟩⟩
  have inj : Set.InjOn f (diskColumns hex (2 * k + 1) W) := by
    rintro ⟨s,n⟩ hi ⟨s',n'⟩ hj eq
    obtain rfl : n = n' := congrArg Prod.snd eq
    have e : (s + W) / 2 = (s' + W) / 2 := congrArg Prod.fst eq
    have h := (block _ hi).2.2.2.2
    have h' := (block _ hj).2.2.2.2
    change (s + (if hex then n else 0)) % 2 = 1 at h
    change (s' + (if hex then n else 0)) % 2 = 1 at h'
    congr 1; omega
  have count := Finset.card_le_card_of_injOn f maps inj
  have width : (Finset.Icc (0 : ℤ) W).card = W + 1 := by rw [Int.card_Icc]; omega
  simpa only [J, card_product, width, row_interval, Nat.mul_comm (W + 1)] using count


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full_disk_deficit (k : ℕ) :
    let M := 2 * k + 1
    let W := 2 * M + 1
    (W : ℝ) ^ 2 / 4 ≤ π * (W / 2 : ℝ) ^ 2 - (diskColumns false M W).card := by
  intro M W
  have hc : ((diskColumns false M W).card : ℝ) ≤ (M : ℝ) * (W + 1 : ℝ) := by
    exact_mod_cast strip_disk_upper false k W
  have hw : (W : ℝ) = 2 * (M : ℝ) + 1 := by dsimp [W]; push_cast; ring
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg (W / 2 : ℝ))]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem strip_disk_lower (hex : Bool) (k j W : ℕ)
    (fits : (2 * j + 1) ^ 2 + (2 * k + 1) ^ 2 ≤ W ^ 2) :
    (2*k+1) * (2*j+1) ≤ (diskColumns hex (2*k+1) W).card := by
  let J := (Finset.Icc (-(j : ℤ)) j) ×ˢ (Finset.Icc (-(k : ℤ)) k)
  let shift (n : ℤ) := (1 - (if hex then n else 0)) % 2
  let f (i : ℤ × ℤ) := (2*i.1 + shift i.2, i.2)
  have fits' : (2*(j:ℤ)+1)^2 + (2*(k:ℤ)+1)^2 ≤ (W:ℤ)^2 := by exact_mod_cast fits
  have maps : Set.MapsTo f J (diskColumns hex (2*k+1) W) := by
    rintro ⟨s,n⟩ hi
    obtain ⟨hs,hn⟩ := mem_product.mp hi
    rw [mem_Icc] at hs hn
    have horizontal : |2*s + shift n| ≤ 2*(j:ℤ)+1 := by
      rw [abs_le]; dsimp [shift]; omega
    have hw : 2*(j:ℤ)+1 ≤ W := by nlinarith [sq_nonneg (2*(k:ℤ)+1)]
    have hsq := sq_le_sq.mpr (horizontal.trans_eq (abs_of_nonneg (by positivity)).symm)
    apply mem_filter.mpr
    constructor
    · apply mem_product.mpr
      exact ⟨mem_Icc.mpr (abs_le.mp (horizontal.trans hw)),
        by simpa [show (2*k+1)/2=k by omega] using mem_Icc.mpr hn⟩
    · constructor
      · dsimp [f,shift]; omega
      · have hrow : |n| ≤ k := abs_le.mpr hn
        have hsquare : n^2 ≤ (k:ℤ)^2 := sq_le_sq.mpr (by simpa using hrow)
        rcases hex with _ | _
        · change 9*(2*s + shift n)^2 + 1*(6*n)^2 ≤ 9*(W:ℤ)^2
          nlinarith
        · change 9*(2*s + shift n)^2 + 3*(3*n+1)^2 ≤ 9*(W:ℤ)^2
          nlinarith [hn.2]
  have inj : Set.InjOn f J := by
    rintro ⟨s,n⟩ _ ⟨s',n'⟩ _ h
    obtain rfl : n = n' := congrArg Prod.snd h
    have a : 2*s + shift n = 2*s' + shift n := congrArg Prod.fst h
    congr 1; omega
  have count := Finset.card_le_card_of_injOn f maps inj
  simpa only [J, card_product, row_interval, Nat.mul_comm (2 * j + 1)] using count


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem support_moments {ι : Type*} (I : Finset ι) (z : ι → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (inside : ∀ i ∈ I, ‖z i‖ ≤ r) :
    diskMu1 I z ≤ r ∧ diskMu2 I z ≤ r^2 := by
  by_cases h : I.Nonempty
  · have N : (0 : ℝ) < I.card := Nat.cast_pos.mpr (card_pos.mpr h)
    constructor
    · apply (div_le_iff₀ N).2
      calc
        _ ≤ ∑ i ∈ I, ‖z i‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ I, r := sum_le_sum inside
        _ = _ := by simp [mul_comm]
    · apply (div_le_iff₀ N).2
      calc
        _ ≤ ∑ _ ∈ I, r^2 := sum_le_sum fun i hi =>
          pow_le_pow_left₀ (norm_nonneg _) (inside i hi) 2
        _ = _ := by simp [mul_comm]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, diskMu1, diskMu2, hr]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gain_four_radii {ι : Type*} (I : Finset ι) (z : ι → ℂ) {r R : ℝ}
    (hr : 0 ≤ r) (hR : 0 < R) (radius : r ≤ R) (inside : ∀ i ∈ I, ‖z i‖ ≤ r) :
    3 / 5 * (I.card : ℝ) ≤ diskGain I z r R (4*R) := by
  obtain ⟨m1,m2⟩ := support_moments I z hr inside
  have m1' := m1.trans radius
  have m2' := m2.trans (pow_le_pow_left₀ hr radius 2)
  have env : diskV I z R ≤ (2*R)^2 := by
    unfold diskV
    nlinarith [mul_le_mul_of_nonneg_left m1' hR.le]
  have root := Real.sqrt_le_sqrt env
  rw [Real.sqrt_sq (by positivity)] at root
  have rootPos := Real.sqrt_pos.mpr (diskV_pos I z hR)
  have ratio : 2 ≤ 4*R / Real.sqrt (diskV I z R) := (le_div_iff₀ rootPos).2 (by linarith)
  have v : R / (4*R)^2 = 1 / (16*R) := by field_simp; ring
  have l := Real.log_le_log (by norm_num : (0:ℝ)<2) ratio
  have c1 : 1 / (16*R) * diskMu1 I z ≤ 1/16 := by
    rw [one_div_mul_eq_div]; apply (div_le_iff₀ (by positivity)).2; linarith
  have vr : 1 / (16*R) * r ≤ 1/16 := by
    rw [one_div_mul_eq_div]; apply (div_le_iff₀ (by positivity)).2; linarith
  have c2 : (1 / (16*R))^2 * diskMu2 I z ≤ 1/256 := by
    rw [div_pow, one_pow, one_div_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have tail : (1 / (16*R))^2 * diskMu2 I z / (2*(1 - 1/(16*R)*r)) ≤ 1/480 :=
    (div_le_iff₀ (by linarith)).2 (by linarith)
  unfold diskGain
  rw [v, mul_comm (3/5 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [Real.log_two_gt_d9]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem reflected_sum_nonpos {α : Type*} (I : Finset α)
    (f : α → ℤ) (r : α → α) (inj : Function.Injective r)
    (flip : ∀ a, f (r a) = -f a) (stay : ∀ a ∈ I, 0 < f a → r a ∈ I) :
    ∑ a ∈ I, f a ≤ 0 := by
  classical
  let P := I.filter (fun a => 0 < f a)
  let N := I.filter (fun a => ¬ 0 < f a)
  have image : P.image r ⊆ N := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨mem,pos⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨stay b mem pos, by rw [flip]; omega⟩
  have cmp := sum_le_sum_of_injOn (f := f) (g := fun i => -f i) r inj.injOn image
    (fun a _ => by simp [flip]) (fun a ha _ => by have := (mem_filter.mp ha).2; omega)
  rw [sum_neg_distrib] at cmp
  have split := I.sum_filter_add_sum_filter_not (fun a => 0 < f a) f
  change (∑ a ∈ P, f a) + (∑ a ∈ N, f a) = _ at split
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem reflect_index (c : ℤ) : Function.Injective
    (fun i : ℤ × ℤ => (i.1,c-i.2)) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ eqn
  have hx : x=x' := congrArg Prod.fst eqn
  have hy : c-y=c-y' := congrArg Prod.snd eqn
  exact Prod.ext hx (by omega)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disk_ordinate_bounds (hex : Bool) (M W : ℕ) :
    let I := diskColumns hex M W
    if hex then -(2 * I.card : ℤ) ≤ ∑ i ∈ I, ordinate hex i.2 ∧
      ∑ i ∈ I, ordinate hex i.2 ≤ (I.card : ℤ)
    else ∑ i ∈ I, ordinate hex i.2 = 0 := by
  let I := diskColumns hex M W
  have top : (∑ i ∈ I, i.2) ≤ 0 := by
    apply reflected_sum_nonpos _ _ _ (reflect_index 0) (fun _ => by simp)
    intro i hi pos
    obtain ⟨⟨hx,hl,hu⟩,par,en⟩ :
        _ ∧ _ ∧ _ := by simpa only [I,diskColumns,mem_filter,mem_product,mem_Icc] using hi
    simp only [I,diskColumns,mem_filter,mem_product,mem_Icc,zero_sub]
    refine ⟨⟨hx,by omega,by omega⟩,?_,?_⟩
    · cases hex <;> simp_all; omega
    · cases hex <;> simp only [diskEnergy, ordinate, Bool.false_eq_true, ↓reduceIte] at en ⊢ <;>
        nlinarith
  cases hex
  · change (∑ i ∈ I, ordinate false i.2) = 0
    have bot : (∑ i ∈ I, -i.2) ≤ 0 := by
      apply reflected_sum_nonpos _ _ _ (reflect_index 0) (fun _ => by simp)
      intro i hi _
      simp only [I,diskColumns,mem_filter,mem_product,mem_Icc,zero_sub] at hi ⊢
      obtain ⟨⟨hx,lo,hi⟩,par,en⟩ := hi
      exact ⟨⟨hx,by omega,by omega⟩,par, by simpa [diskEnergy,ordinate] using en⟩
    rw [sum_neg_distrib] at bot
    have eqn : (∑ i ∈ I, i.2) = 0 := by omega
    simp [ordinate, ← mul_sum, eqn]
  · change -(2 * I.card : ℤ) ≤ _ ∧ _ ≤ (I.card : ℤ)
    have bot : (∑ i ∈ I, (-i.2 - 1)) ≤ 0 := by
      apply reflected_sum_nonpos _ _ _ (reflect_index (-2)) (fun _ => by dsimp; omega)
      intro i hi pos
      simp only [I,diskColumns,mem_filter,mem_product,mem_Icc] at hi ⊢
      obtain ⟨⟨hx,lo,hi⟩,par,en⟩ := hi
      refine ⟨⟨hx,by omega,by omega⟩,by simp_all; omega,?_⟩
      simp only [diskEnergy,ordinate,↓reduceIte] at en ⊢
      nlinarith
    simp only [sum_sub_distrib,sum_neg_distrib,sum_const,nsmul_eq_mul,mul_one] at bot
    simp only [ordinate, ↓reduceIte, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    dsimp only [I] at bot top ⊢
    omega



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disk_centroid_uniform (hex : Bool) {ω : ℝ} (hp : 0 ≤ ω) (M W : ℕ) :
    diskMu1 (diskColumns hex M W) (columnNode hex ω) ≤
      if hex then ω * sqrt 3 / 3 else 0 := by
  rw [column_first_moment hex hp]
  have h := disk_ordinate_bounds hex M W
  cases hex
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    simp [h]
  · simp only [↓reduceIte] at h ⊢
    let I := diskColumns true M W
    have ha : |(∑ i ∈ I, ordinate true i.2 : ℤ)| ≤ 2*(I.card : ℤ) := by
      rw [abs_le]
      exact ⟨h.1,by linarith [h.2]⟩
    have hr : |((∑ i ∈ I, ordinate true i.2 : ℤ):ℝ)| ≤ 2*(I.card:ℝ) := by exact_mod_cast ha
    by_cases empty : I.card = 0
    · change _ / (6 * (I.card:ℝ)) ≤ _
      simp only [empty, Nat.cast_zero, mul_zero, div_zero]
      positivity
    · have : (0:ℝ) < I.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero empty)
      change ω * sqrt 3 * _ / (6 * (I.card:ℝ)) ≤ _
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg hp (sqrt_nonneg 3))]

end GammaMeasure

end
end

-- 来源单元：GammaExtrapolation
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
namespace GammaMeasure

open Finset NumberField InnerProductSpace
open scoped ContDiff




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem projected_jet_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {L : ℕ} (f : Fin L → E)
    (hd : Module.finrank ℂ E = Fintype.card (Fin L)) (j : Fin L)
    (c : Fin L → ℂ) (diagonal : ℂ) (jet err : E) (hdiag : 1 ≤ ‖diagonal‖)
    (identity : jet = (∑ i ∈ Iio j, c i • f i) + diagonal • f j + err) :
    let u := gramSchmidtOrthonormalBasis hd f j
    ‖inner ℂ u (f j)‖ ≤ ‖inner ℂ u jet‖ + ‖err‖ := by
  intro u
  have early : inner ℂ u (∑ i ∈ Iio j, c i • f i) = 0 := by
    rw [inner_sum]
    apply sum_eq_zero
    intro i hi
    rw [inner_smul_right, gramSchmidtOrthonormalBasis_inv_triangular hd f (mem_Iio.mp hi),
      mul_zero]
  have rel : diagonal * inner ℂ u (f j) = inner ℂ u jet - inner ℂ u err := by
    rw [identity, inner_add_right, inner_add_right, early, zero_add, inner_smul_right]
    abel
  have unit : ‖u‖ = 1 := (gramSchmidtOrthonormalBasis hd f).orthonormal.norm_eq_one j
  have rest := norm_inner_le_norm (𝕜 := ℂ) u err
  rw [unit, one_mul] at rest
  calc
    ‖inner ℂ u (f j)‖ ≤ ‖diagonal‖ * ‖inner ℂ u (f j)‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hdiag
    _ = ‖inner ℂ u jet - inner ℂ u err‖ := by rw [← norm_mul, rel]
    _ ≤ ‖inner ℂ u jet‖ + ‖inner ℂ u err‖ := norm_sub_le _ _
    _ ≤ ‖inner ℂ u jet‖ + ‖err‖ := add_le_add le_rfl rest



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized_jet_at_node {F : ℂ → ℂ} {z : ℂ} {R B : ℝ} (t : ℕ)
    (analytic : DiffContOnCl ℂ F (Metric.ball z 1)) (node : ‖z‖ + 1 ≤ R)
    (onDisk : ∀ w : ℂ, ‖w‖ ≤ R → ‖F w‖ ≤ B) :
    ‖iteratedDeriv t F z / (t.factorial : ℂ)‖ ≤ B := by
  have circle (w : ℂ) (hw : w ∈ Metric.sphere z 1) : ‖F w‖ ≤ B := by
    have dist : ‖w - z‖ = 1 := mem_sphere_iff_norm.mp hw
    apply onDisk
    calc
      ‖w‖ = ‖w - z + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ R := by linarith
  have bound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le t
    (by norm_num : (0 : ℝ) < 1) analytic circle
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  simpa [mul_comm] using bound



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem projected_column_from_disk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {L : ℕ} (f : Fin L → E)
    (hd : Module.finrank ℂ E = Fintype.card (Fin L)) (j : Fin L) (c : Fin L → ℂ)
    (diagonal : ℂ) (jet err : E) (hdiag : 1 ≤ ‖diagonal‖)
    (identity : jet = (∑ i ∈ Iio j, c i • f i) + diagonal • f j + err)
    (F : ℂ → ℂ) (z : ℂ) (t : ℕ) (R decay outer δ gain initial last : ℝ)
    (analytic : DiffContOnCl ℂ F (Metric.ball z 1)) (node : ‖z‖ + 1 ≤ R)
    (interp : ∀ w : ℂ, ‖w‖ ≤ R →
      ‖F w‖ ≤ Real.sqrt L * (decay * outer + δ * gain * initial))
    (residual : ‖err‖ ≤ Real.sqrt L * δ * last)
    (scalarJet : inner ℂ (gramSchmidtOrthonormalBasis hd f j) jet =
      iteratedDeriv t F z / (t.factorial : ℂ)) :
    ‖inner ℂ (gramSchmidtOrthonormalBasis hd f j) (f j)‖ ≤
      Real.sqrt L * (decay * outer + δ * (gain * initial + last)) := by
  have projected := projected_jet_error f hd j c diagonal jet err hdiag identity
  dsimp only at projected
  rw [scalarJet] at projected
  have bound := add_le_add (normalized_jet_at_node t analytic node interp) residual
  apply (projected.trans bound).trans_eq
  ring




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem extrapolation_at_embedding {K : Type*} [Field K] [NumberField K]
    {L cap : ℕ} (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin L) K) (hA : A.det ≠ 0)
    (I : Finset (Fin L)) (hr : I.card ≤ cap) (hcap : cap < L) (d Φ₀ Φ ρ B : ℝ)
    (hd : (Module.finrank ℚ K : ℝ) ≤ d) (hΦ₀ : 0 ≤ Φ₀) (hρ : 0 ≤ ρ) (hB : 0 < B)
    (h₀ : ∀ j ∈ I, absAffLogHeight (fun i ↦ A i j) ≤ Φ₀)
    (h₁ : ∀ j, j ∉ I → absAffLogHeight (fun i ↦ A i j) ≤ Φ) :
    let f (j : Fin L) : EuclideanSpace ℂ (Fin L) :=
      WithLp.toLp 2 (fun i ↦ φ (A i j))
    let g := gramSchmidtOrthonormalBasis (show Module.finrank ℂ (EuclideanSpace ℂ (Fin L)) =
      Fintype.card (Fin L) by simp) f
    let q := (cap : ℝ) / ((L : ℝ) - cap)
    (∀ j, ‖inner ℂ (g j) (f j)‖ ≤ Real.sqrt L * (if j ∈ I then Real.exp ρ else B)) →
      Real.exp (-(d * (Φ + q * Φ₀) + q * ρ + (1 + q) * (d + 1) / 2 * Real.log L)) ≤ B := by
  classical
  intro f g q projected
  let w := InfinitePlace.mk φ
  let b := EuclideanSpace.basisFun (Fin L) ℂ
  have mat : b.toBasis.toMatrix f = φ.mapMatrix A := by
    ext i j
    rw [b.toBasis.toMatrix_apply]
    rfl
  have det : ‖b.toBasis.det f‖ = w A.det := by
    rw [b.toBasis.det_apply, mat, ← RingHom.map_det, InfinitePlace.apply]
  have bound := projected_determinant b f (by simp) _ projected
  rw [det] at bound
  have hl : (0 : ℝ) < L := by exact_mod_cast (Nat.zero_le cap).trans_lt hcap
  have pos : 0 < w A.det := by
    rw [← InfinitePlace.norm_embedding_eq]
    exact norm_pos_iff.mpr ((map_ne_zero _).mpr hA)
  have budget (j : Fin L) : 0 < Real.sqrt L * (if j ∈ I then Real.exp ρ else B) := by
    apply mul_pos (Real.sqrt_pos.mpr hl)
    split <;> positivity
  have upper := Real.log_le_log pos bound
  rw [Real.log_prod (fun j _ ↦ (budget j).ne')] at upper
  have logs (j : Fin L) :
      Real.log (Real.sqrt L * (if j ∈ I then Real.exp ρ else B)) =
      Real.log L / 2 + (if j ∈ I then ρ else Real.log B) := by
    by_cases hj : j ∈ I
    · rw [ite_eq_left hj, ite_eq_left hj,
        Real.log_mul (Real.sqrt_pos.mpr hl).ne' (Real.exp_ne_zero _),
        Real.log_exp, Real.log_sqrt hl.le]
    · rw [ite_eq_right hj, ite_eq_right hj, Real.log_mul (Real.sqrt_pos.mpr hl).ne' hB.ne',
        Real.log_sqrt hl.le]
  simp_rw [logs] at upper
  rw [Finset.sum_add_distrib, Finset.sum_ite] at upper
  have filt : univ.filter (fun j : Fin L ↦ j ∈ I) = I := by ext; simp
  have comp : univ.filter (fun j : Fin L ↦ j ∉ I) = Iᶜ := by ext; simp
  have hcard : I.card ≤ L := hr.trans hcap.le
  simp only [filt, comp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    card_compl, Nat.cast_sub hcard] at upper
  have hrc : (I.card : ℝ) ≤ cap := by exact_mod_cast hr
  have hcl : (cap : ℝ) < L := by exact_mod_cast hcap
  have qq : (I.card : ℝ) ≤ q * ((L : ℝ) - I.card) := by
    dsimp [q]
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hcl)]
    nlinarith [mul_le_mul_of_nonneg_right hrc hl.le]
  apply determinant_comparison L I.card d Φ₀ Φ ρ (Real.log L) (Real.log (w A.det)) B q
    (hrc.trans_lt hcl) ((Nat.cast_nonneg _).trans hd) hΦ₀ hρ
    (Real.log_nonneg (by exact_mod_cast (Nat.zero_le cap).trans_lt hcap)) hB qq
    (lemma4_det_lower w A hA d Φ₀ Φ hd I h₀ h₁)
  linarith


abbrev extrapolation_of_projected_lengths {K : Type*} [Field K] [NumberField K]
    {L cap : ℕ} (w : InfinitePlace K) := @extrapolation_at_embedding K _ _ L cap w.embedding



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized_jet_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : E →L[ℂ] ℂ) (F : ℂ → E) (smooth : ContDiff ℂ ∞ F) (t : ℕ) (z : ℂ) :
    iteratedDeriv t (u ∘ F) z / (t.factorial : ℂ) =
      u ((t.factorial : ℂ)⁻¹ • iteratedDeriv t F z) := by
  have commute (n : ℕ) : iteratedDeriv n (u ∘ F) = u ∘ iteratedDeriv n F := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
      funext x
      have hd := smooth.differentiable_iteratedDeriv n
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))
      exact (u.hasFDerivAt.comp_hasDerivAt x (hd x).hasDerivAt).deriv
  rw [commute, Function.comp_apply, map_smul]
  simp [div_eq_inv_mul]




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem projected_column_of_disk_jets {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {L : ℕ}
    (f : Fin L → E) (dim : Module.finrank ℂ E = Fintype.card (Fin L)) (j : Fin L)
    (I : Finset ι) (nodes : ι → ℂ) (rstar R₀ R₁ Lstar S₁ S₂ M₁ δ E₀ E₁ : ℝ) (t₀ : ℕ)
    (hN : 2 ≤ I.card) (hr : 0 ≤ rstar) (hR₀ : rstar + 1 ≤ R₀) (hR₁ : R₀ < R₁)
    (hδ : 0 ≤ δ) (hE₀ : 0 ≤ E₀) (inside : ∀ s ∈ I, ‖nodes s‖ ≤ rstar)
    (sep : ∀ s ∈ I, ∀ a ∈ I.erase s, 2 ≤ ‖nodes s - nodes a‖)
    (lower : ∀ s ∈ I, Lstar ≤ ∑ a ∈ I.erase s, Real.log ‖nodes s - nodes a‖)
    (sum₁ : ∀ s ∈ I, ∑ a ∈ I.erase s, ‖nodes s - nodes a‖⁻¹ ≤ S₁ / 2)
    (sum₂ : ∀ s ∈ I, ∑ a ∈ I.erase s, (‖nodes s - nodes a‖⁻¹) ^ 2 ≤ S₂ / 4)
    (F : ℂ → E) (smooth : ContDiff ℂ ∞ F)
    (outer : ∀ z : ℂ, ‖z‖ = R₁ → ‖F z‖ ≤ Real.sqrt L * M₁)
    (initial : ∀ s ∈ I, ∀ l < t₀, ∃ v ∈ Submodule.span ℂ (f '' Set.Iio j),
      ‖(l.factorial : ℂ)⁻¹ • iteratedDeriv l F (nodes s) - v‖ ≤ Real.sqrt L * δ * E₀)
    (a : ι) (ha : a ∈ I) (t : ℕ) (c : Fin L → ℂ) (diagonal : ℂ) (hdiag : 1 ≤ ‖diagonal‖)
    (err : E) (residual : ‖err‖ ≤ Real.sqrt L * δ * E₁)
    (jet : (t.factorial : ℂ)⁻¹ • iteratedDeriv t F (nodes a) =
      (∑ i ∈ Iio j, c i • f i) + diagonal • f j + err) :
    ‖inner ℂ (gramSchmidtOrthonormalBasis dim f j) (f j)‖ ≤ Real.sqrt L *
      (Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * M₁ +
        δ * (diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ * E₀ + E₁)) := by
  let u := innerSL ℂ (gramSchmidtOrthonormalBasis dim f j)
  have unit : ‖u‖ = 1 := (innerSL_apply_norm ℂ _).trans
    ((gramSchmidtOrthonormalBasis dim f).orthonormal.norm_eq_one j)
  have contract (x : E) : ‖u x‖ ≤ ‖x‖ := by simpa only [unit, one_mul] using u.le_opNorm x
  have kill : Submodule.span ℂ (f '' Set.Iio j) ≤ LinearMap.ker u.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, hi, rfl⟩
    exact gramSchmidtOrthonormalBasis_inv_triangular dim f hi
  have jets (s : ι) (hs : s ∈ I) (l : ℕ) (hl : l < t₀) :
      ‖iteratedDeriv l (u ∘ F) (nodes s) / (l.factorial : ℂ)‖ ≤ Real.sqrt L * δ * E₀ := by
    obtain ⟨v, hv, he⟩ := initial s hs l hl
    have zero : u v = 0 := kill hv
    rw [normalized_jet_map u F smooth]
    exact (by simpa only [map_sub, zero, sub_zero] using
      (contract ((l.factorial : ℂ)⁻¹ • iteratedDeriv l F (nodes s) - v)).trans he)
  have hol : Differentiable ℂ (u ∘ F) := u.differentiable.comp (smooth.differentiable (by simp))
  have onDisk := disk_interpolation_bound I nodes rstar R₀ R₁ Lstar S₁ S₂
    (Real.sqrt L * M₁) (Real.sqrt L * δ * E₀) t₀ hN hr hR₀ hR₁ (by positivity)
    inside sep lower sum₁ sum₂ (u ∘ F) hol.diffContOnCl
    (fun z hz ↦ (contract (F z)).trans (outer z hz)) jets
  apply projected_column_from_disk f dim j c diagonal _ err hdiag jet (u ∘ F) (nodes a) t
    R₀ _ M₁ δ _ E₀ E₁ hol.diffContOnCl (by linarith [inside a ha]) _ residual
    (normalized_jet_map u F smooth t (nodes a)).symm
  intro z hz
  exact (onDisk z hz).trans_eq (by ring)




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem determinant_of_disk_jets_at_embedding {K ι : Type*} [Field K] [NumberField K]
    [DecidableEq ι]
    {L cap : ℕ} (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin L) K) (hA : A.det ≠ 0)
    (I₀ : Finset (Fin L)) (hcap : cap < L) (hrank : I₀.card ≤ cap)
    (d Φ₀ Φ ρ : ℝ) (hd : (Module.finrank ℚ K : ℝ) ≤ d) (hΦ₀ : 0 ≤ Φ₀) (hρ : 0 ≤ ρ)
    (height₀ : ∀ j ∈ I₀, absAffLogHeight (fun i ↦ A i j) ≤ Φ₀)
    (height₁ : ∀ j, j ∉ I₀ → absAffLogHeight (fun i ↦ A i j) ≤ Φ)
    (ordered : ∀ j ∉ I₀, ∀ i ∈ I₀, i < j)
    (I : Finset ι) (nodes : ι → ℂ) (rstar R₀ R₁ Lstar S₁ S₂ M₁ δ E₀ E₁ : ℝ) (t₀ : ℕ)
    (hN : 2 ≤ I.card) (hr : 0 ≤ rstar) (hR₀ : rstar + 1 ≤ R₀) (hR₁ : R₀ < R₁)
    (hδ : 0 ≤ δ) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hM : 0 < M₁)
    (inside : ∀ s ∈ I, ‖nodes s‖ ≤ rstar)
    (sep : ∀ s ∈ I, ∀ a ∈ I.erase s, 2 ≤ ‖nodes s - nodes a‖)
    (lower : ∀ s ∈ I, Lstar ≤ ∑ a ∈ I.erase s, Real.log ‖nodes s - nodes a‖)
    (sum₁ : ∀ s ∈ I, ∑ a ∈ I.erase s, ‖nodes s - nodes a‖⁻¹ ≤ S₁ / 2)
    (sum₂ : ∀ s ∈ I, ∑ a ∈ I.erase s, (‖nodes s - nodes a‖⁻¹) ^ 2 ≤ S₂ / 4)
    (F : ℂ → EuclideanSpace ℂ (Fin L)) (smooth : ContDiff ℂ ∞ F)
    (outer : ∀ z : ℂ, ‖z‖ = R₁ → ‖F z‖ ≤ Real.sqrt L * M₁) :
    let f (j : Fin L) : EuclideanSpace ℂ (Fin L) :=
      WithLp.toLp 2 (fun i ↦ φ (A i j))
    let q := (cap : ℝ) / ((L : ℝ) - cap)
    (∀ j ∈ I₀, ‖f j‖ ≤ Real.sqrt L * Real.exp ρ) →
    (∀ s ∈ I, ∀ l < t₀, ∃ v ∈ Submodule.span ℂ (f '' (I₀ : Set (Fin L))),
      ‖(l.factorial : ℂ)⁻¹ • iteratedDeriv l F (nodes s) - v‖ ≤ Real.sqrt L * δ * E₀) →
    (∀ j ∉ I₀, ∃ a ∈ I, ∃ (t : ℕ) (c : Fin L → ℂ) (u : ℂ) (e : EuclideanSpace ℂ (Fin L)),
      1 ≤ ‖u‖ ∧ ‖e‖ ≤ Real.sqrt L * δ * E₁ ∧
        (t.factorial : ℂ)⁻¹ • iteratedDeriv t F (nodes a) =
          (∑ i ∈ Iio j, c i • f i) + u • f j + e) →
    Real.exp (-(d * (Φ + q * Φ₀) + q * ρ + (1 + q) * (d + 1) / 2 * Real.log L)) ≤
      Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * M₁ +
        δ * (diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ * E₀ + E₁) := by
  classical
  intro f q early initial late
  have gpos : 0 ≤ diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ := by unfold diskG0; positivity
  apply extrapolation_at_embedding φ A hA I₀ hrank hcap d Φ₀ Φ ρ _ hd hΦ₀ hρ
    (by positivity) height₀ height₁
  intro j
  by_cases hj : j ∈ I₀
  · rw [ite_eq_left hj]
    apply le_trans (norm_inner_le_norm _ _) _
    rw [OrthonormalBasis.norm_eq_one, one_mul]
    exact early j hj
  · rw [ite_eq_right hj]
    obtain ⟨a, ha, t, c, u, e, hu, he, eqn⟩ := late j hj
    apply projected_column_of_disk_jets f (by simp) j I nodes rstar R₀ R₁ Lstar S₁ S₂
      M₁ δ E₀ E₁ t₀ hN hr hR₀ hR₁ hδ hE₀ inside sep lower sum₁ sum₂ F smooth outer _
      a ha t c u hu e he eqn
    intro s hs l hl
    obtain ⟨v, hv, ev⟩ := initial s hs l hl
    exact ⟨v, Submodule.span_mono (Set.image_mono (fun i hi ↦ ordered j hj i hi)) hv, ev⟩


abbrev determinant_of_disk_jets {K ι : Type*} [Field K] [NumberField K] [DecidableEq ι]
    {L cap : ℕ} (w : InfinitePlace K) :=
  @determinant_of_disk_jets_at_embedding K ι _ _ _ L cap w.embedding




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ordered_jet_pivots {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : ℕ} (f : Fin N → V) :
    ∃ P : Finset (Fin N), ∀ b : ℕ,
      let S := {i : Fin N | i ∈ P ∧ i.val < b}
      LinearIndepOn K f S ∧ Submodule.span K (f '' S) =
        Submodule.span K (f '' {i : Fin N | i.val < b}) := by
  classical
  let U (b : ℕ) := {i : Fin N | i.val < b}
  let P := Finset.univ.filter (fun i : Fin N ↦ f i ∉ Submodule.span K (f '' U i.val))
  let S (b : ℕ) := {i : Fin N | i ∈ P ∧ i.val < b}
  refine ⟨P, ?_⟩
  change ∀ b, LinearIndepOn K f (S b) ∧ Submodule.span K (f '' S b) = Submodule.span K (f '' U b)
  intro b
  induction b with
  | zero => simp [S, U]
  | succ b ih =>
    by_cases hb : b < N
    · let i : Fin N := ⟨b, hb⟩
      have eqi (x : Fin N) : x = i ↔ x.val = b := Fin.ext_iff
      have nextU : U (b + 1) = insert i (U b) := by
        ext x
        change x.val < b + 1 ↔ x = i ∨ x.val < b
        rw [eqi]; omega
      by_cases h : i ∈ P
      · have nextS : S (b + 1) = insert i (S b) := by
          ext x
          change x ∈ P ∧ x.val < b + 1 ↔ x = i ∨ (x ∈ P ∧ x.val < b)
          by_cases hx : x = i
          · subst x
            exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨h, Nat.lt_succ_self b⟩⟩
          · have ne := (eqi x).not.mp hx
            have ltiff : x.val < b + 1 ↔ x.val < b := by omega
            simp only [hx, false_or, ltiff]
        have outside : f i ∉ Submodule.span K (f '' S b) := by
          rw [ih.2]
          exact (Finset.mem_filter.mp h).2
        rw [nextU, nextS]
        exact ⟨ih.1.insert outside, by simp only [Set.image_insert_eq, Submodule.span_insert, ih.2]⟩
      · have nextS : S (b + 1) = S b := by
          ext x
          change x ∈ P ∧ x.val < b + 1 ↔ x ∈ P ∧ x.val < b
          by_cases hx : x = i
          · subst x; simp [h]
          · have ne := (eqi x).not.mp hx
            have ltiff : x.val < b + 1 ↔ x.val < b := by omega
            rw [ltiff]
        have inside : f i ∈ Submodule.span K (f '' U b) := by
          by_contra out
          exact h (mem_filter.mpr ⟨mem_univ _,out⟩)
        rw [nextS, nextU, Set.image_insert_eq, Submodule.span_insert_eq_span inside]
        exact ih
    · have lo (x : Fin N) : x.val < b := lt_of_lt_of_le x.isLt (Nat.le_of_not_gt hb)
      simpa [S, U, lo, fun x ↦ (lo x).trans (Nat.lt_succ_self b)] using ih



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ordered_jet_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : ℕ} (f : Fin N → V) (full : Submodule.span K (Set.range f) = ⊤) :
    ∃ (e : Fin (Module.finrank K V) ↪o Fin N) (b : Module.Basis (Fin (Module.finrank K V)) K V),
      (∀ j, b j = f (e j)) ∧ ∀ c : ℕ,
        Submodule.span K (f '' {i : Fin N | i ∈ Set.range e ∧ i.val < c}) =
        Submodule.span K (f '' {i : Fin N | i.val < c}) := by
  classical
  obtain ⟨P, prefixes⟩ := ordered_jet_pivots (K := K) f
  have all := prefixes N
  have endSet : {i : Fin N | i ∈ P ∧ i.val < N} = (P : Set (Fin N)) := by
    ext i; simp
  have allSet : {i : Fin N | i.val < N} = Set.univ := Set.eq_univ_of_forall Fin.isLt
  dsimp only at all
  rw [endSet, allSet, Set.image_univ, full] at all
  let b : Module.Basis P K V := Module.Basis.mk all.1 (by
    rw [← Set.image_eq_range f (P : Set (Fin N)), all.2])
  have card := (Module.finrank_eq_card_finset_basis b).symm
  refine ⟨P.orderEmbOfFin card, b.reindex (P.orderIsoOfFin card).symm.toEquiv, ?_, ?_⟩
  · intro j
    simp [b, Finset.coe_orderIsoOfFin_apply]
  · intro c
    rw [P.range_orderEmbOfFin card]
    exact (prefixes c).2

end GammaMeasure

end
end

