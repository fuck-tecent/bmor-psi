import Conjectures.TwinPrimes.GouRatiosFixedShifts.Defs
import Conjectures.TwinPrimes.GouRatiosFixedShifts.SingularSeries

/- The normalized factors and their bounds specialize EulerKernel and
EulerContinuation in GouRatiosPointwiseContinuation, revision a072e191a. -/
open scoped Topology
open Complex Set Filter
namespace GouFixed.Model
noncomputable section

def F (p : ℕ) (z : ℂ) : ℂ :=
  if p.Prime then (1-2/(p:ℂ)+(p:ℂ)^(-1-z))/(1-1/(p:ℂ))^2 else 1

def FP (z : ℂ) := ∏' p : ℕ, F p z

def D (z : ℂ) := riemannZeta z * FP z

def Xi (z : ℂ) := 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Gamma z * cos ((Real.pi : ℂ)*z/2)

theorem F_bound (p:ℕ) {δ:ℝ} (_hδ:0<δ) {z:ℂ} (hz:δ≤z.re) :
    ‖F p z-1‖≤4*((p:ℝ)^(-1-δ)+(p:ℝ)^(-2:ℝ)) := by
  unfold F
  split_ifs with hp
  · have hpR : (2:ℝ)≤p:=by exact_mod_cast hp.two_le
    have hp0:(0:ℝ)<p:=by linarith
    have hpinv : ‖(p:ℂ)⁻¹‖≤1/2 := by
      rw [norm_inv,Complex.norm_natCast]
      exact (inv_le_comm₀ hp0 (by norm_num)).mpr (by norm_num; exact hp.two_le)
    have hden : 1/2≤‖1-1/(p:ℂ)‖ := by
      have hh:=norm_sub_norm_le (1:ℂ) ((p:ℂ)⁻¹)
      simp only [norm_one,one_div] at *
      linarith
    have hd : 1-1/(p:ℂ)≠0:=norm_pos_iff.mp (by linarith)
    have he : (1-2/(p:ℂ)+(p:ℂ)^(-1-z))/(1-1/(p:ℂ))^2-1=
        ((p:ℂ)^(-1-z)-(1/(p:ℂ))^2)/(1-1/(p:ℂ))^2 := by field_simp; ring
    rw [he,norm_div,norm_pow]
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith))).mpr
    have hpow : ‖(p:ℂ)^(-1-z)‖≤(p:ℝ)^(-1-δ) := by
      rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp0]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      simp only [Complex.sub_re,Complex.neg_re,Complex.one_re]
      linarith
    have hsq : ‖(1/(p:ℂ))^2‖=(p:ℝ)^(-2:ℝ) := by
      rw [norm_pow,norm_div,norm_one,Complex.norm_natCast,Real.rpow_neg hp0.le,Real.rpow_two]
      ring
    have hh:‖(p:ℂ)^(-1-z)-(1/(p:ℂ))^2‖≤(p:ℝ)^(-1-δ)+(p:ℝ)^(-2:ℝ):=
      (norm_sub_le _ _).trans (by rw [hsq]; linarith)
    have hn:0≤(p:ℝ)^(-1-δ)+(p:ℝ)^(-2:ℝ):=by positivity
    have hd2:1/4≤‖1-1/(p:ℂ)‖^2:=by nlinarith
    nlinarith
  · simp only [sub_self,norm_zero]
    positivity

theorem F_diff (p:ℕ) : Differentiable ℂ (F p) := by
  unfold F
  by_cases hp:p.Prime
  · simp only [hp,ite_true]
    have hpow:Differentiable ℂ (fun z:ℂ=>(p:ℂ)^(-1-z)):=
      ((differentiable_const (-1:ℂ)).sub differentiable_id).const_cpow (Or.inl (by exact_mod_cast hp.ne_zero))
    exact ((differentiable_const _).add hpow).div_const _
  · simp only [hp,ite_false]
    exact differentiable_const _

theorem FP_diff {δ:ℝ} (hδ:0<δ) :
    DifferentiableOn ℂ (FP) {z:ℂ|δ<z.re} := by
  have hU:IsOpen {z:ℂ|δ<z.re}:=isOpen_lt continuous_const Complex.continuous_re
  have hs:Summable (fun p:ℕ=>4*((p:ℝ)^(-1-δ)+(p:ℝ)^(-2:ℝ))):=
    ((Real.summable_nat_rpow.mpr (by linarith : -1-δ< -1)).add
      (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ)< -1))).mul_left 4
  have hu:HasProdLocallyUniformlyOn (fun p z=>F p z) (FP) {z:ℂ|δ<z.re}:=by
    apply hasProdLocallyUniformlyOn_of_forall_compact hU
    intro K hKU hK
    have hh:=hs.hasProdUniformlyOn_nat_one_add (f:=fun p z=>F p z-1) hK
      (.of_forall fun p z hz=>F_bound p hδ (hKU hz).le)
      (fun p=>((F_diff p).continuous.continuousOn).sub continuousOn_const)
    simpa [FP] using! hh
  exact (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hu).differentiableOn
    (.of_forall fun S=>DifferentiableOn.fun_finsetProd (fun p _=>(F_diff p).differentiableOn)) hU

theorem FP_analytic {z:ℂ} (hz:0<z.re) : AnalyticAt ℂ (FP) z := by
  exact (FP_diff (show 0<z.re/2 by linarith)).analyticAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by dsimp; linarith))

theorem F_one (p:ℕ) : F p 1=1 := by
  unfold F
  split_ifs with hp
  · have hden:1-1/(p:ℂ)≠0:=by
      intro he
      have hpC:(p:ℂ)≠0:=by exact_mod_cast hp.ne_zero
      have hh:=sub_eq_zero.mp he
      have hh1:(p:ℂ)=1:=by apply (eq_div_iff hpC).mp at hh; simpa using hh
      have hn:p=1:=by exact_mod_cast hh1
      exact hp.ne_one hn
    rw [show (-1:ℂ)-1= -2 by ring,Complex.cpow_neg,Complex.cpow_ofNat]
    field_simp
    ring
  · rfl

theorem FP_one : FP 1=1 := by simp only [FP,F_one,tprod_one]


theorem F_multipliable {z : ℂ} (hz : 0 < z.re) : Multipliable (fun p => F p z) := by
  have hs : Summable (fun p : ℕ => 4*((p:ℝ)^(-1-z.re)+(p:ℝ)^(-2:ℝ))) :=
    ((Real.summable_nat_rpow.mpr (by linarith : -1-z.re < -1)).add
      (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ)< -1))).mul_left 4
  have herr := hs.of_nonneg_of_le (fun p => norm_nonneg (F p z - 1)) (fun p => F_bound p hz le_rfl)
  simpa using multipliable_one_add_of_summable herr

private def invEuler (p : ℕ) (z : ℂ) : ℂ := if p.Prime then 1-(p:ℂ)^(-(1+z)) else 1

private theorem invEuler_hasProd {z : ℂ} (hz : 0 < z.re) :
    HasProd (fun p => invEuler p z) (riemannZeta (1+z))⁻¹ := by
  have hre : 1 < (1+z).re := by simp [hz]
  have hn := riemannZeta_ne_zero_of_one_le_re hre.le
  have hp : HasProd (fun p : Nat.Primes => 1-(p:ℂ)^(-(1+z))) (riemannZeta (1+z))⁻¹ := by
    simpa using (riemannZeta_eulerProduct_hasProd hre).inv₀ hn
  convert (hasProd_subtype_iff_mulIndicator (s := {p : ℕ | p.Prime})
    (f := fun p : ℕ => 1-(p:ℂ)^(-(1+z)))).mp hp using 1
  funext p
  simp [invEuler, Set.mulIndicator_apply]

theorem cfun_eq {z : ℂ} (hz : 0 < z.re) (h1 : z ≠ 1) : GouLegendre.Cfun z = Xi z * D z := by
  have he := (invEuler_hasProd hz).mul (F_multipliable hz).hasProd
  have hA : GouLegendre.Aker (-z) 0 0 z = (riemannZeta (1+z))⁻¹ * FP z := by
    unfold FP
    rw [← he.tprod_eq]
    unfold GouLegendre.Aker
    apply tprod_congr
    intro p
    by_cases hp : p.Prime
    · simp only [invEuler, F, hp, ite_true, zero_add, neg_add_cancel, add_zero, sub_zero,
        Complex.cpow_neg_one, one_div]
      rw [show -(1+z) = -1-z by ring]
      ring
    · simp [invEuler, F, hp]
  have hnot (n : ℕ) : z ≠ -(n:ℂ) := by
    intro h
    rw [h, Complex.neg_re, Complex.natCast_re] at hz
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hre : 1 < (1+z).re := by simp [hz]
  have hn := riemannZeta_ne_zero_of_one_le_re hre.le
  rw [GouLegendre.Cfun, hA, riemannZeta_one_sub hnot h1]
  unfold D Xi
  field_simp

private def oddFactor (p : ℕ) (z : ℂ) : ℂ :=
  if p.Prime ∧ 2<p then (1-1/((p:ℂ)-1)^2)*(1+(p:ℂ)^(-z)/((p:ℂ)-2)) else 1

private theorem oddFactor_eq {p : ℕ} (h2 : p ≠ 2) (z : ℂ) : F p z = oddFactor p z := by
  by_cases hp : p.Prime
  · have hg : 2 < p := lt_of_le_of_ne hp.two_le h2.symm
    have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hp1 : (p:ℂ)-1 ≠ 0 := by exact_mod_cast (show (p:ℤ)-1≠0 by omega)
    have hp2 : (p:ℂ)-2 ≠ 0 := by exact_mod_cast (show (p:ℤ)-2≠0 by omega)
    simp only [F, oddFactor, hp, hg, and_self, ite_true]
    rw [show (-1:ℂ)-z=(-1)+(-z) by ring, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]
    field_simp
    ring
  · simp [F, oddFactor, hp]

theorem FP_eq {z : ℂ} (hz : 0 < z.re) :
    FP z = (2 : ℂ)^(1-z) * ∏' p : ℕ, oddFactor p z := by
  have hs := (F_multipliable hz).hasProd
  have h2 : F 2 z = (2 : ℂ)^(1-z) := by
    norm_num [F, Complex.cpow_sub _ _ (by norm_num : (2:ℂ)≠0), Complex.cpow_neg_one]
    ring
  have ha := hs.congr_cofinite₀ (s := {2}) (g := fun p => oddFactor p z)
    (by intro p hp; simp only [Finset.mem_singleton] at hp; subst p; rw [h2]; exact Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num)))
    (fun p hp => oddFactor_eq (by simpa using hp) z)
  have he := ha.tprod_eq
  have hu : oddFactor 2 z = 1 := by simp [oddFactor]
  simp only [Finset.prod_singleton, h2, hu] at he
  rw [he]
  unfold FP
  have hn : (2 : ℂ)^(1-z) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
  field_simp

theorem D_hasSum {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun h : ℕ => if 0<h ∧ Even h then
      ((2 : ℝ) * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2<p), ((p:ℝ)-1)/((p:ℝ)-2) : ℝ) *
        (h:ℂ)^(-z) else 0) (D z) := by
  have H := GouFixed.series_expansion z hz
  rw [D, FP_eq (by linarith : 0<z.re)]
  unfold oddFactor
  convert H using 1
  ring

end
end GouFixed.Model
