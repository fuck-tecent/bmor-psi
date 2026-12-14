import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part015
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part013
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part008

section
namespace GoldbachDot.HinzGoldenLineNonvanishing
open HinzGoldenEulerBoundary HinzGoldenPrincipalGrowth HinzGoldenEuler
open HinzMitsuiNormGrouping HinzMitsuiAngularContinuation HinzMitsuiAngularSeries
open HinzMitsuiUnweightedSector HinzAbelContinuation
open Filter Asymptotics Set Complex
open scoped Topology

theorem mode_ne_zero_on_one {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {k : ℤ} (hk : k≠0) (y : ℝ) :
    continued (centeredCoeff ht hn hr k) (1+I*(y:ℂ)) ≠ 0 := by
  let F := continued (centeredCoeff ht hn hr k)
  let H := continued (centeredCoeff ht hn hr (2*k))
  let z (x : ℝ) : ℂ := (x:ℂ)+I*(y:ℂ)
  let w (x : ℝ) : ℂ := (x:ℂ)+2*I*(y:ℂ)
  let L := 𝓝[>] (1:ℝ)
  have hzre (x) : (z x).re = x := by simp [z,Complex.mul_re]
  have hwre (x) : (w x).re = x := by simp [w,Complex.mul_re]
  have hpos : ∀ᶠ x in L, 1 < x := eventually_mem_nhdsWithin
  have hz : Tendsto z L (𝓝 (z 1)) := by
    have hc : Continuous z := by unfold z; fun_prop
    exact hc.continuousAt.continuousWithinAt
  have hw : Tendsto w L (𝓝 (w 1)) := by
    have hc : Continuous w := by unfold w; fun_prop
    exact hc.continuousAt.continuousWithinAt
  have hopen : IsOpen {a : ℂ | (1:ℝ)/2 < a.re} := isOpen_lt continuous_const Complex.continuous_re
  have hFd : DifferentiableAt ℂ F (z 1) :=
    (angular_centered_holomorphic ht hn hr k).differentiableAt
      (hopen.mem_nhds (by norm_num [hzre]))
  have hHd : DifferentiableAt ℂ H (w 1) :=
    (angular_centered_holomorphic ht hn hr (2*k)).differentiableAt
      (hopen.mem_nhds (by norm_num [hwre]))
  intro hzero
  have hF0 : F (z 1) = 0 := by simpa [F,z] using hzero
  have hF' := hFd.isBigO_sub.comp_tendsto hz
  have hF : (fun x => F (z x)) =O[L] (fun x => x-1) := by
    have hnorm : (fun x => ‖z x-z 1‖) = (fun x => ‖x-1‖) := by
      funext x
      have he : z x-z 1 = ((x-1:ℝ):ℂ) := by unfold z; push_cast; ring
      rw [he,Complex.norm_real,Real.norm_eq_abs]
    rw [← isBigO_norm_right, ← hnorm]
    simpa [Function.comp_def,hF0] using hF'.norm_right
  have hH : (fun x => H (w x)) =O[L] (fun _ => (1:ℝ)) :=
    (hHd.continuousAt.tendsto.comp hw).isBigO_one ℝ
  have hP : (fun x : ℝ => angularL ht hn hr 0 (x:ℂ)) =O[L] (fun x => (x-1)⁻¹) := by
    apply IsBigO.of_bound (2*(17+|idealDensity r s|))
    filter_upwards [hpos,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (1:ℝ)<2))] with x hx hx2
    have hxp : 0 < x-1 := by linarith
    have hpos' : 0 ≤ (17+|idealDensity r s|)/(x-1) := by positivity
    have hxle : x ≤ (2:ℝ) := le_of_lt (mem_Iio.mp hx2)
    have h := (principal_bound ht hn hr hx).trans (mul_le_mul_of_nonneg_right hxle hpos')
    simp only [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hxp.le)]
    convert h using 1 <;> ring
  have hprod := ((hP.pow 3).mul (hF.pow 4)).mul hH
  have hsimple : (fun x : ℝ => ((x-1)⁻¹)^3 * (x-1)^4 * 1) =ᶠ[L] (fun x => x-1) := by
    filter_upwards [hpos] with x hx
    have h : x-1≠0 := sub_ne_zero.mpr hx.ne'
    field_simp
  have hsmall := hprod.congr' (EventuallyEq.rfl) hsimple
  have hlimit : Tendsto (fun x : ℝ => angularL ht hn hr 0 (x:ℂ)^3 * F (z x)^4 * H (w x)) L (𝓝 0) := by
    apply hsmall.trans_tendsto
    have hc : Continuous (fun x : ℝ => x-1) := by fun_prop
    have hh : Tendsto (fun x : ℝ => x-1) L (𝓝 ((1:ℝ)-1)) := hc.continuousAt.continuousWithinAt
    simpa only [sub_self] using hh
  have hnlim := hlimit.norm
  have hlt : ∀ᶠ x : ℝ in L, ‖angularL ht hn hr 0 (x:ℂ)^3 * F (z x)^4 * H (w x)‖ < 1 :=
    hnlim.eventually (Iio_mem_nhds (by norm_num : ‖(0:ℂ)‖ < (1:ℝ)))
  obtain ⟨x,hx,hxs⟩ := (hpos.and hlt).exists
  have hk2 : 2*k ≠ 0 := mul_ne_zero (by decide) hk
  have h1 : F (z x)=angularL ht hn hr k (z x) := by
    dsimp only [F]
    rw [nonzero_mode_agrees ht hn hr k hk (by simpa [hzre] using hx),angularL,
      HinzGoldenEuler.angularCoeff_tsum_eq ht hn hr k (z x) (by simpa [hzre] using hx)]
  have h2 : H (w x)=angularL ht hn hr (2*k) (w x) := by
    dsimp only [H]
    rw [nonzero_mode_agrees ht hn hr (2*k) hk2 (by simpa [hwre] using hx),angularL,
      HinzGoldenEuler.angularCoeff_tsum_eq ht hn hr (2*k) (w x) (by simpa [hwre] using hx)]
  rw [h1,h2] at hxs
  exact (not_lt_of_ge (boundary_euler_three_four_one ht hn hr k hx y)) hxs

end GoldbachDot.HinzGoldenLineNonvanishing

end

section
namespace GoldbachDot.HinzMitsuiPrincipalDeletion
open HinzGoldenEuler HinzMitsuiFiniteEuler HinzMitsuiFiniteRemoval HinzMitsuiFiniteContinuation
open HinzMitsuiAngularContinuation HinzMitsuiNormGrouping HinzMitsuiModes HinzMitsuiAngle
open HinzMitsuiShifted HinzBadPrimePowers HinzVaughan HinzAbelContinuation
open scoped Classical NumberField BigOperators

local instance : Fact (¬IsSquare (QuadraticAlgebra.discr (1:ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

abbrev PS := IsDedekindDomain.HeightOneSpectrum (𝓞 K)

noncomputable def fromHeight : PS ↪ Ideal GI :=
  ⟨fun P=>toGoldenIdeals P.asIdeal,fun P P' h=>IsDedekindDomain.HeightOneSpectrum.ext (toGoldenIdeals.injective h)⟩

theorem fromHeight_prime (p : PS) : Prime (fromHeight p) := by
  have hne : fromHeight p≠⊥ := by
    intro h
    have hh : toGoldenIdeals (⊥ : Ideal (𝓞 K))=⊥ := Ideal.map_bot
    exact p.ne_bot (toGoldenIdeals.injective (h.trans hh.symm))
  apply (Ideal.prime_iff_isPrime hne).mpr
  letI : p.asIdeal.IsPrime := p.isPrime
  exact Ideal.map_isPrime_of_equiv ringTransport.symm

noncomputable def badHeight (Q : Ideal GI) : Finset PS :=
  ((badPrimes Q).finite_toSet.preimage_embedding fromHeight).toFinset

theorem mem_badHeight {Q : Ideal GI} (hQ : Q≠⊥) {p : PS} :
    p∈badHeight Q ↔ fromHeight p∣Q := by
  rw [badHeight,Set.Finite.mem_toFinset]
  change fromHeight p∈badPrimes Q ↔ _
  rw [mem_badPrimes hQ]
  exact ⟨And.right,fun h=>⟨fromHeight_prime p,h⟩⟩

noncomputable def localFactor {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (p : PS) (z : ℂ) : ℂ :=
  1-idealMode ht hn hr k (fromHeight p)*(Ideal.absNorm p.asIdeal:ℂ)^(-z)

theorem localFactor_ne_zero {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (p : PS) {z : ℂ} (hz : 0<z.re) :
    localFactor ht hn hr k p z≠0 := by
  have hp2 := two_le_prime_norm (fromHeight_prime p)
  rw [normI_eq_absNorm] at hp2
  change (2:ℝ)≤Ideal.absNorm (toGoldenIdeals p.asIdeal) at hp2
  rw [transport_absNorm] at hp2
  have hpN : (1:ℝ)<Ideal.absNorm p.asIdeal := by linarith
  have hh : ‖idealMode ht hn hr k (fromHeight p)*(Ideal.absNorm p.asIdeal:ℂ)^(-z)‖<1 := by
    rw [norm_mul,idealMode_norm ht hn hr k _ (fromHeight_prime p).ne_zero,one_mul,
      ←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hpN),Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hpN (neg_neg_of_pos hz)
  intro h
  have hh' := congrArg norm (eq_of_sub_eq_zero h).symm
  simp only [norm_one] at hh'
  linarith

noncomputable def removedAngular {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (Q : Ideal GI) (z : ℂ) : ℂ :=
  continued (centeredCoeff ht hn hr k) z * ∏ p∈badHeight Q,localFactor ht hn hr k p z

theorem removed_holomorphic {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (Q : Ideal GI) :
    DifferentiableOn ℂ (removedAngular ht hn hr k Q) {z : ℂ | (1:ℝ)/2<z.re} := by
  unfold removedAngular
  apply (angular_centered_holomorphic ht hn hr k).mul
  apply DifferentiableOn.fun_finsetProd
  intro p _ z _
  have hn0 : (Ideal.absNorm p.asIdeal:ℂ)≠0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr p.ne_bot)
  have hh : DifferentiableAt ℂ (fun y : ℂ => (Ideal.absNorm p.asIdeal:ℂ)^(-y)) z :=
    (differentiableAt_id (x:=z)).neg.const_cpow (Or.inl hn0)
  apply DifferentiableAt.differentiableWithinAt
  have hc₁ : DifferentiableAt ℂ (fun _ : ℂ=>(1:ℂ)) z := differentiableAt_const _
  have hc₂ : DifferentiableAt ℂ (fun _ : ℂ=>idealMode ht hn hr k (fromHeight p)) z := differentiableAt_const _
  exact hc₁.sub (hc₂.mul hh)

theorem removed_nonzero_on_one {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {k : ℤ} (hk : k≠0) (Q : Ideal GI) (y : ℝ) :
    removedAngular ht hn hr k Q (1+Complex.I*(y:ℂ))≠0 := by
  unfold removedAngular
  refine mul_ne_zero (HinzGoldenLineNonvanishing.mode_ne_zero_on_one ht hn hr hk y) ?_
  exact Finset.prod_ne_zero_iff.mpr fun p _=>localFactor_ne_zero ht hn hr k p (by simp [Complex.mul_re])

 

theorem removed_principal_agrees {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {k : ℤ} (hk : k≠0) (htk : t=k) (Q : Ideal GI) [Finite (GI ⧸ Q)] (hQ : Q≠⊥)
    (hperiod : (1 : MulChar (GI ⧸ Q) ℂ) (Ideal.Quotient.mk Q (periodUnit : GI))*wave t 1=1)
    (z : ℂ) (hz : 1<z.re) :
    removedAngular ht hn hr k Q z=LSeries (twistedCoeff ht hn hr (1 : MulChar (GI ⧸ Q) ℂ) t) z := by
  let w := twistedIdeal ht hn hr (1 : MulChar (GI ⧸ Q) ℂ) t
  let l (p : PS) := localFactor ht hn hr k p z
  let c (p : PS) := if p∈badHeight Q then l p else 1
  have h0 : w ⊥=0 := by simp [w,twistedIdeal]
  obtain ⟨hP,hS⟩ := weightedTransport w (twistedIdeal_mul ht hn hr _ hperiod)
    (twistedIdeal_one ht hn hr _ hperiod) h0 (twistedIdeal_norm_le ht hn hr _) z hz
  have h1 : HasProd (fun p=>c p) (∏ p∈badHeight Q,l p) := by
    have hh : HasProd c (∏ p∈badHeight Q,c p) :=
      hasProd_prod_of_ne_finset_one (fun p hp=>ite_eq_right hp)
    have he : (∏ p∈badHeight Q,c p)=∏ p∈badHeight Q,l p :=
      Finset.prod_congr rfl fun p hp=>ite_eq_left hp
    exact he ▸ hh
  have h2 := (angularContinuation_hasProd ht hn hr k hk z hz).mul h1
  have hl (p : PS) :
      (1-idealMode ht hn hr k (toGoldenIdeals p.asIdeal)*(Ideal.absNorm p.asIdeal:ℂ)^(-z))⁻¹*c p =
      (1-w (toGoldenIdeals p.asIdeal)*(Ideal.absNorm p.asIdeal:ℂ)^(-z))⁻¹ := by
    change (l p)⁻¹*c p = (1-w (fromHeight p)*(Ideal.absNorm p.asIdeal:ℂ)^(-z))⁻¹
    rw [show w (fromHeight p) = if fromHeight p ∣ Q then 0 else idealMode ht hn hr k (fromHeight p)
      from principal_local_twist ht hn hr hQ (fromHeight_prime p) htk]
    by_cases hp : p∈badHeight Q
    · unfold c
      rw [ite_eq_left hp,ite_eq_left ((mem_badHeight hQ).mp hp),zero_mul,sub_zero,inv_one]
      exact inv_mul_cancel₀ (localFactor_ne_zero ht hn hr k p (zero_lt_one.trans hz))
    · unfold c
      rw [ite_eq_right hp,ite_eq_right (fun h=>hp ((mem_badHeight hQ).mpr h)),mul_one]
      rfl
  have h3 := h2.congr_fun (fun p=>(hl p).symm)
  have h4 := h3.unique hP
  rw [weightedCoeff_tsum w h0 z hS] at h4
  exact h4

end GoldbachDot.HinzMitsuiPrincipalDeletion

end

section
namespace GoldbachDot.HinzMitsuiSquaredExtension
open HinzVaughan HinzAbelContinuation HinzMitsuiAngle HinzMitsuiShifted
open HinzMitsuiFiniteSquare HinzMitsuiFiniteContinuation HinzMitsuiPrincipalDeletion

 


theorem squared_series_extension {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (hQ : Q≠⊥) (ψ : MulChar (GI ⧸ Q) ℂ)
    (hcompat : ψ (Ideal.Quotient.mk Q (periodUnit : GI))*wave t 1=1) (ht₀ : t≠0) :
    ∃ H : ℂ→ℂ, DifferentiableOn ℂ H {z : ℂ | (1:ℝ)/2<z.re} ∧
      ∀ z : ℂ, 1<z.re → H z=LSeries (twistedCoeff ht hn hr (ψ^2) (2*t)) z := by
  have hcomp := compatible_squared ψ hcompat
  by_cases hψ : ψ^2=1
  · rw [hψ] at hcomp ⊢
    obtain ⟨k,he⟩ := principal_compatible_is_integer hcomp
    have hk : k≠0 := by
      intro h
      rw [h,Int.cast_zero] at he
      exact ht₀ (by linarith)
    refine ⟨removedAngular ht hn hr k Q,removed_holomorphic ht hn hr k Q,?_⟩
    intro z hz
    exact removed_principal_agrees ht hn hr hk he Q hQ hcomp z hz
  · refine ⟨continued (twistedCoeff ht hn hr (ψ^2) (2*t)),?_ ,?_⟩
    · exact finite_angular_holomorphic ht hn hr Q _ hψ _
    · intro z hz
      exact finite_angular_agrees ht hn hr Q _ hψ _ hz

end GoldbachDot.HinzMitsuiSquaredExtension

end

section
namespace GoldbachDot.HinzMitsuiFinitePositivity
open Complex HinzEulerPositivity

 


theorem re_log_comb_nonneg_disk {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re + (-log (1 - a * z ^ 2)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by simp only [Complex.norm_of_nonneg ha₀, ha₁]
  have hac₁ : ‖a * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hac₀
  have hz₂ : ‖z^2‖≤1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  have hac₂ : ‖a * z ^ 2‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz₂).trans_lt hac₀
  rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log hac₀).mul_left 3).add
    ((hasSum_re <| hasSum_taylorSeries_neg_log hac₁).mul_left 4) |>.add
    (hasSum_re <| hasSum_taylorSeries_neg_log hac₂) |>.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul, sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re]
    have hzn : ‖z^n‖≤1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
    have hsq : 0≤1-‖z^n‖^2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hzn)
    convert (show 0 ≤ a^n * (2 * ((z ^ n).re + 1) ^ 2 + (1-‖z^n‖^2)) by positivity) using 1
    ring

theorem norm_three_four_one_disk {ι : Type*} (A : ι → ℝ) (Z : ι → ℂ)
    (hA : Summable A) (hAm : ∀ j, 0 ≤ A j ∧ A j < 1) (hZ : ∀ j, ‖Z j‖ ≤ 1) :
    1 ≤ ‖factorL (fun j => (A j : ℂ)) ^ 3 *
      factorL (fun j => (A j : ℂ) * Z j) ^ 4 *
      factorL (fun j => (A j : ℂ) * Z j ^ 2)‖ := by
  have h₀ : Summable (fun j => ‖(A j : ℂ)‖) := by
    simpa only [Complex.norm_of_nonneg (hAm _).1] using hA
  have h₁ : Summable (fun j => ‖(A j : ℂ) * Z j‖) := by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hA
    intro j
    rw [norm_mul,Complex.norm_of_nonneg (hAm j).1]
    exact mul_le_of_le_one_right (hAm j).1 (hZ j)
  have h₂ : Summable (fun j => ‖(A j : ℂ) * Z j^2‖) := by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hA
    intro j
    rw [norm_mul,Complex.norm_of_nonneg (hAm j).1,norm_pow]
    exact mul_le_of_le_one_right (hAm j).1 (pow_le_one₀ (norm_nonneg _) (hZ j))
  have H₀ := h₀.of_norm.clog_one_sub.neg
  have H₁ := h₁.of_norm.clog_one_sub.neg
  have H₂ := h₂.of_norm.clog_one_sub.neg
  have H₀' := (hasSum_re H₀.hasSum).summable.mul_left 3
  have H₁' := (hasSum_re H₁.hasSum).summable.mul_left 4
  have H₂' := (hasSum_re H₂.hasSum).summable
  simp only [factorL, ← exp_nat_mul, Nat.cast_ofNat, ← exp_add, norm_exp, add_re, mul_re,
    re_ofNat, im_ofNat, zero_mul, sub_zero, Real.one_le_exp_iff]
  rw [re_tsum H₀,re_tsum H₁,re_tsum H₂, ← tsum_mul_left, ← tsum_mul_left,
      ← H₀'.tsum_add H₁', ← (H₀'.add H₁').tsum_add H₂']
  exact tsum_nonneg fun j => re_log_comb_nonneg_disk (hAm j).1 (hAm j).2 (hZ j)


end GoldbachDot.HinzMitsuiFinitePositivity

end

section
namespace GoldbachDot.HinzMitsuiFiniteBoundary
open HinzGoldenEuler HinzGoldenEulerBoundary HinzEulerPositivity HinzMitsuiFinitePositivity
open HinzMitsuiModes HinzMitsuiShifted HinzMitsuiFiniteEuler HinzMitsuiFiniteSquare
open HinzVaughan HinzMitsuiFiniteContinuation
open scoped Classical NumberField BigOperators
open Complex
noncomputable section

local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (1 : ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

 

theorem twistedCoeff_euler {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ)
    (hcompat : ψ (Ideal.Quotient.mk Q (HinzMitsuiAngle.periodUnit : GI))*wave t 1=1)
    (z : ℂ) (hz : 1<z.re) :
    HasProd (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K)=>
      (1-twistedIdeal ht hn hr ψ t (toGoldenIdeals P.asIdeal) *
        (Ideal.absNorm P.asIdeal:ℂ)^(-z))⁻¹)
      (LSeries (twistedCoeff ht hn hr ψ t) z) := by
  let w := twistedIdeal ht hn hr ψ t
  have h0 : w ⊥=0 := by simp [w,twistedIdeal]
  obtain ⟨hP,hS⟩ := weightedTransport w (twistedIdeal_mul ht hn hr ψ hcompat)
    (twistedIdeal_one ht hn hr ψ hcompat) h0 (twistedIdeal_norm_le ht hn hr ψ) z hz
  rw [weightedCoeff_tsum w h0 z hS] at hP
  exact hP

 

theorem finite_boundary_three_four_one {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ)
    (hcompat : ψ (Ideal.Quotient.mk Q (HinzMitsuiAngle.periodUnit : GI))*wave t 1=1)
    {x : ℝ} (hx : 1<x) (y : ℝ) :
    1 ≤ ‖angularL ht hn hr 0 x ^ 3 *
        LSeries (twistedCoeff ht hn hr ψ t) ((x:ℂ)+I*(y:ℂ)) ^ 4 *
        LSeries (twistedCoeff ht hn hr (ψ^2) (2*t)) ((x:ℂ)+2*I*(y:ℂ))‖ := by
  let PS := IsDedekindDomain.HeightOneSpectrum (𝓞 K)
  let N (P : PS) := Ideal.absNorm P.asIdeal
  let A (P : PS) := (N P : ℝ)^(-x)
  let Z (P : PS) := twistedIdeal ht hn hr ψ t (toGoldenIdeals P.asIdeal) *
    (N P:ℂ)^(-(I*(y:ℂ)))
  have hN (P : PS) : 1<N P := by
    have h0 : N P≠0 := fun h=>P.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    have h1 : N P≠1 := fun h=>P.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    omega
  have hN₁ (P : PS) : (1:ℝ)<N P := by exact_mod_cast hN P
  have hp (P : PS) : (0:ℝ)<N P := zero_lt_one.trans (hN₁ P)
  have hj (P : PS) : toGoldenIdeals P.asIdeal≠⊥ := by
    intro h
    have h' : toGoldenIdeals (⊥ : Ideal (𝓞 K))=⊥ := Ideal.map_bot
    exact P.ne_bot (toGoldenIdeals.injective (h.trans h'.symm))
  have ha (P : PS) : 0≤A P ∧ A P<1 := by
    dsimp [A]
    exact ⟨by positivity,Real.rpow_lt_one_of_one_lt_of_neg (hN₁ P) (by linarith)⟩
  have hZ (P : PS) : ‖Z P‖≤1 := by
    dsimp [Z]
    rw [norm_mul,←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (hp P)]
    simpa [Complex.mul_re] using twistedIdeal_norm_le (t:=t) ht hn hr ψ (toGoldenIdeals P.asIdeal)
  let E : PS ↪ Ideal GI := ⟨fun P=>toGoldenIdeals P.asIdeal,
    fun P P' h=>IsDedekindDomain.HeightOneSpectrum.ext (toGoldenIdeals.injective h)⟩
  have hA : Summable A := by
    have h := (goldenAngular_summable ht hn hr 0 (x:ℂ) (by simpa using hx)).comp_injective E.injective
    change Summable (fun P : PS => ‖idealMode ht hn hr 0 (toGoldenIdeals P.asIdeal) *
      (Ideal.absNorm (toGoldenIdeals P.asIdeal):ℂ)^(-(x:ℂ))‖) at h
    have he (P : PS) : ‖idealMode ht hn hr 0 (toGoldenIdeals P.asIdeal) *
        (Ideal.absNorm (toGoldenIdeals P.asIdeal):ℂ)^(-(x:ℂ))‖ = A P := by
      rw [mode_zero ht hn hr (hj P),one_mul,transport_absNorm]
      change ‖(N P:ℂ)^(-(x:ℂ))‖ = A P
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (hp P)]
      simp [A]
    simpa only [he] using h
  have hp0 := goldenAngularEuler_hasProd ht hn hr 0 (x:ℂ) (by simpa using hx)
  have hp1 := twistedCoeff_euler ht hn hr Q ψ hcompat ((x:ℂ)+I*(y:ℂ)) (by simpa [Complex.mul_re] using hx)
  have hp2 := twistedCoeff_euler ht hn hr Q (ψ^2) (compatible_squared ψ hcompat)
    ((x:ℂ)+2*I*(y:ℂ)) (by simpa [Complex.mul_re] using hx)
  have local0 (P : PS) : idealMode ht hn hr 0 (toGoldenIdeals P.asIdeal) *
      (N P:ℂ)^(-(x:ℂ)) = (A P:ℂ) := by
    rw [mode_zero ht hn hr (hj P),one_mul]
    dsimp [A]
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (hp P).le, Complex.ofReal_neg]
  have local1 (P : PS) : twistedIdeal ht hn hr ψ t (toGoldenIdeals P.asIdeal) *
      (N P:ℂ)^(-((x:ℂ)+I*(y:ℂ))) = (A P:ℂ)*Z P := by
    have hnz : (N P:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (hN P)).ne'
    rw [neg_add, Complex.cpow_add _ _ hnz]
    dsimp [Z]
    have h := local0 P
    rw [mode_zero ht hn hr (hj P),one_mul] at h
    rw [h]
    ring
  have local2 (P : PS) : twistedIdeal ht hn hr (ψ^2) (2*t) (toGoldenIdeals P.asIdeal) *
      (N P:ℂ)^(-((x:ℂ)+2*I*(y:ℂ))) = (A P:ℂ)*Z P^2 := by
    have hnz : (N P:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (hN P)).ne'
    rw [neg_add, Complex.cpow_add _ _ hnz,←twistedIdeal_square ht hn hr ψ]
    dsimp [Z]
    have h := local0 P
    rw [mode_zero ht hn hr (hj P),one_mul] at h
    rw [h,show -(2*I*(y:ℂ)) = (2:ℕ)*(-(I*(y:ℂ))) by push_cast; ring,
      Complex.cpow_nat_mul,mul_pow]
    ring
  have h0 : HasProd (fun P => (1-(A P:ℂ))⁻¹) (angularL ht hn hr 0 x) :=
    hp0.congr_fun fun P => congrArg (fun w : ℂ => (1-w)⁻¹) (local0 P).symm
  have h1 : HasProd (fun P => (1-(A P:ℂ)*Z P)⁻¹) (LSeries (twistedCoeff ht hn hr ψ t) ((x:ℂ)+I*(y:ℂ))) :=
    hp1.congr_fun fun P => congrArg (fun w : ℂ => (1-w)⁻¹) (local1 P).symm
  have h2 : HasProd (fun P => (1-(A P:ℂ)*Z P^2)⁻¹)
      (LSeries (twistedCoeff ht hn hr (ψ^2) (2*t)) ((x:ℂ)+2*I*(y:ℂ))) :=
    hp2.congr_fun fun P => congrArg (fun w : ℂ => (1-w)⁻¹) (local2 P).symm
  have haabs (P : PS) : ‖(A P : ℂ)‖ = A P := Complex.norm_of_nonneg (ha P).1
  have hZ₁ (P : PS) : ‖(A P:ℂ)*Z P‖≤A P := by
    rw [norm_mul,haabs]; exact mul_le_of_le_one_right (ha P).1 (hZ P)
  have hZ₂ (P : PS) : ‖(A P:ℂ)*Z P^2‖≤A P := by
    rw [norm_mul,haabs,norm_pow]; exact mul_le_of_le_one_right (ha P).1 (pow_le_one₀ (norm_nonneg _) (hZ P))
  have s0 : Summable (fun P => ‖(A P : ℂ)‖) := by simpa only [haabs] using hA
  have s1 := Summable.of_nonneg_of_le (fun P : PS=>norm_nonneg ((A P:ℂ)*Z P)) hZ₁ hA
  have s2 := Summable.of_nonneg_of_le (fun P : PS=>norm_nonneg ((A P:ℂ)*Z P^2)) hZ₂ hA
  have e0 := factorL_eq_of_hasProd _ s0.of_norm (fun P => by rw [haabs]; exact (ha P).2) h0
  have e1 := factorL_eq_of_hasProd _ s1.of_norm (fun P => (hZ₁ P).trans_lt (ha P).2) h1
  have e2 := factorL_eq_of_hasProd _ s2.of_norm (fun P => (hZ₂ P).trans_lt (ha P).2) h2
  simpa only [e0,e1,e2] using norm_three_four_one_disk A Z hA ha hZ

end
end GoldbachDot.HinzMitsuiFiniteBoundary

end
