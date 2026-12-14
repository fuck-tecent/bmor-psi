import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part033
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part010

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 Filter
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 650000 in
def stationaryMode (M T : ℝ) (g : ℕ) (s : ℕ × ℕ) (k l : ℤ) :=
  T < boxOscillation M (2^s.1) (2^s.2) g k l ∧ ¬ separatedBox M (2^s.2) g k l

set_option maxHeartbeats 650000 in
theorem modePortion_congr (W : ℝ → ℂ) (h : ℕ) (M Δ η : ℝ) {P Q : ℕ → ℕ × ℕ → ℤ → ℤ → Prop}
    (eq : ∀ g s k l, P g s k l ↔ Q g s k l) :
    modePortion W h M Δ η P = modePortion W h M Δ η Q := by
  have he : P = Q := by funext g s k l;exact propext (eq g s k l)
  rw [he]

set_option maxHeartbeats 650000 in
theorem finite_region_split (W : ℝ → ℂ) (hW : ContDiff ℝ 2 W) (h : ℕ) {M : ℝ} (hm : 0 < M) (Δ η T : ℝ) :
    finiteDualBoxSum h M Δ η W =
      (modePortion W h M Δ η (weakMode M T)+modePortion W h M Δ η (smallZeroMode M T)) +
      (modePortion W h M Δ η (largeSeparated M T)+modePortion W h M Δ η (stationaryMode M T)) := by
  let S (g : ℕ) (s : ℕ × ℕ) (k l : ℤ) := boxOscillation M (2^s.1) (2^s.2) g k l ≤ T
  let B (g : ℕ) (s : ℕ × ℕ) (k l : ℤ) := T < boxOscillation M (2^s.1) (2^s.2) g k l
  let Q (g : ℕ) (s : ℕ × ℕ) (k l : ℤ) := separatedBox M (2^s.2) g k l
  let Z (_ : ℕ) (_ : ℕ × ℕ) (_ l : ℤ) := l ≠ 0
  let F := modePortion W h M Δ η
  have all : finiteDualBoxSum h M Δ η W = F S + F B := by
    rw [← modePortion_all W hW h hm Δ η,modePortion_split _ _ _ _ _ (fun _ _ _ _ => True) S]
    apply congrArg₂ (·+·)
    · exact modePortion_congr W h M Δ η (by intro g s k l; simp)
    · exact modePortion_congr W h M Δ η (by intro g s k l; simp [S,B])
  have small : F S = F (weakMode M T) + F (smallZeroMode M T) := by
    change modePortion W h M Δ η S = _
    rw [modePortion_split _ _ _ _ _ S Z]
    apply congrArg₂ (·+·)
    · exact modePortion_congr W h M Δ η (by intro g s k l; simp [weakMode,S,Z,and_comm])
    · exact modePortion_congr W h M Δ η (by intro g s k l; by_cases hl : l=0 <;> simp [S,Z,smallZeroMode,hl])
  have large : F B = F (largeSeparated M T) + F (stationaryMode M T) := modePortion_split W h M Δ η B Q
  rw [all,small,large]

set_option maxHeartbeats 650000 in
/-- The entire finite error left by the smoothed correlation reduces to
the large, comparable, physically stationary pairs. -/
theorem finite_stationary_reduction {ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1/300) (h : ℕ) (hh : 1 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (M Δ η B : ℝ), 1 ≤ Δ → Δ ≤ M → η ≤ 1 →
      (h:ℝ) ≤ M → 0 ≤ B → (∀ x ∈ Icc (M/2) (4*M), ‖W x‖ ≤ B) →
      (∀ x ∈ Icc (M/2) (4*M), Δ*‖deriv W x‖ ≤ B) →
      ‖finiteDualBoxSum h M Δ η W - modePortion W h M Δ η (stationaryMode M (M^ν))‖ ≤
        C*(M^(2/3:ℝ)*cutoffVariation W M + B) := by
  obtain ⟨U,hU,HU⟩ := true_weak_portion hν hν' h hh
  obtain ⟨V,hV,HV⟩ := true_small_zero_portion hν hν' h hh
  obtain ⟨D,hD,HD⟩ := true_separated_portion hν
  let S := D*h.divisors.card
  have hS : 0 ≤ S := by dsimp [S]; positivity
  refine ⟨U+V+S,by positivity,?_⟩
  intro W hW M Δ η B hΔ hMΔ he hhM hB hv hd
  have hm := hΔ.trans hMΔ
  have a := HU W hW M Δ η hm hhM
  have b := HV W hW M Δ η hm hhM
  have c := HD W (hW.of_le (by norm_num)) h M Δ η B hΔ hMΔ he hhM hB hv hd
  let X := M^(2/3:ℝ)*cutoffVariation W M
  have hX : 0 ≤ X := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hm) _) (cutoffVariation_nonneg W (zero_le_one.trans hm))
  rw [finite_region_split W hW h (zero_lt_one.trans_le hm) Δ η (M^ν)]
  rw [show ∀ A B C D : ℂ, (A+B)+(C+D)-D=(A+B)+C by intros;ring]
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans (add_le_add a b)) c).trans
  change U*_*(cutoffVariation W M)+V*_*(cutoffVariation W M)+S*B ≤ (U+V+S)*(X+B)
  simp only [mul_assoc]
  change U*X+V*X+S*B ≤ _
  nlinarith only [mul_nonneg hU hB,mul_nonneg hV hB,mul_nonneg hS hX]
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary Filter
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 650000 in
theorem real_core_profile (h g a : ℕ) (r : ℝ) {M : ℝ} (hM : 0 < M) (hh : (h:ℝ) ≤ M)
    (hg : 0 < g) (ha : 0 < a) (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 4) :
    let L := clipShift (Real.log (((g:ℝ)*r)^2/M))
    let L' := clipShift (Real.log (((g:ℝ)*a)^2/M))
    (fun s : ℝ => ((w0 (Real.log (((g:ℝ)*r)^2/(M*s))) * w0 (Real.log (((g:ℝ)*a)^2/(M*s+h))) : ℝ) : ℂ)) =ᶠ[𝓝 t] coreProfile ((L,L'),(h:ℝ)/M) := by
  dsimp only
  have hκ : (h:ℝ)/M ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hM).mpr hh⟩
  filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : (3/8:ℝ)<t) (by linarith [ht.2] : t<5)] with s hs
  have ht' : 0 < s := by linarith [hs.1]
  have hsg : 3/8 ≤ s+(h:ℝ)/M := by linarith [hs.1,hκ.1]
  have logB {v : ℝ} (hv : 3/8 ≤ v) (hv' : v ≤ 6) : -6 ≤ Real.log v ∧ Real.log v ≤ 6 := by
    have hv0 : 0 < v := by linarith
    have h := Real.log_le_sub_one_of_pos hv0
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hv0)
    rw [Real.log_inv] at hi
    have h5 : v⁻¹ ≤ 4 := (inv_le_comm₀ hv0 (by norm_num : (0:ℝ)<4)).mpr (by norm_num; linarith)
    constructor <;> linarith
  have h₁ := logB hs.1.le (by linarith [hs.2])
  have h₂ := logB hsg (by linarith [hs.2,hκ.2])
  have hreg (C v : ℝ) (hC : 0 < C) (hv : 0 < v) :
      Real.log (C/(M*v)) = Real.log (C/M)-Real.log v := by rw [← div_div,Real.log_div (div_pos hC hM).ne' hv.ne']
  have hm : M*s+(h:ℝ) = M*(s+(h:ℝ)/M) := by field_simp <;> ring
  unfold coreProfile
  rw [positiveCoordinate_eq hs.1.le,positiveCoordinate_eq hsg,hm,
    hreg _ s (by positivity) ht',hreg _ _ (by positivity) (by linarith),
    clipped_w0 _ _ h₁.1 h₁.2,clipped_w0 _ _ h₂.1 h₂.2]

set_option maxHeartbeats 650000 in
def continuousRadialCore (W : ℝ → ℂ) (h g a : ℕ) (r x : ℝ) :=
  longitudinal W h g a x*(w0 (Real.log (((g:ℝ)*r)^2/x)):ℝ)

set_option maxHeartbeats 650000 in
theorem boundary_as_core_deriv (W : ℝ → ℂ) (hW : ContDiff ℝ 1 W) (h g a : ℕ)
    {r R x : ℝ} (hg : 0 < g) (ha : 0 < a) (hr : 0 < r) (hR : 0 < R) (hx : 0 < x) :
    radialBoundary W h g a R x r = radialTest (r/R)*deriv (continuousRadialCore W h g a r) x := by
  let D := ((g:ℝ)*r)^2
  have hD : 0 < D := by dsimp only [D]; positivity
  have hlog : HasDerivAt (fun t : ℝ => Real.log (D/t)) (-(1/x)) x := by
    have H := (((hasDerivAt_const x D).div (hasDerivAt_id x) hx.ne').log (div_pos hD hx).ne')
    convert H using 1 <;> simp [id_eq] <;> field_simp [hD.ne',hx.ne'] <;> ring
  have hw := (w0_contDiff.differentiable (by decide) _).hasDerivAt.comp x hlog
  have hl : DifferentiableAt ℝ (longitudinal W h g a) x := by
    unfold longitudinal
    exact (hW.differentiable (by decide) x).mul (Complex.ofRealCLM.differentiableAt.comp x
      ((w0_contDiff.differentiable (by decide) _).comp x (by fun_prop (disch := positivity))))
  have hd := (hl.hasDerivAt.mul hw.ofReal_comp).deriv
  change deriv (continuousRadialCore W h g a r) x = _ at hd
  have he := dyadic_log_argument (Nat.cast_pos.mpr hg) hR (div_pos hr hR) hx
  rw [show R*(r/R)=r by field_simp] at he
  rw [hd]
  simp only [radialBoundary,logWindow,← he,Function.comp_apply,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_div,Complex.ofReal_one,D]
  ring

set_option maxHeartbeats 650000 in
def radialCoreParameter (h g a : ℕ) (r M : ℝ) : (ℝ × ℝ) × ℝ :=
  ((clipShift (Real.log (((g:ℝ)*r)^2/M)),clipShift (Real.log (((g:ℝ)*a)^2/M))),(h:ℝ)/M)
set_option maxHeartbeats 650000 in
theorem radial_core_model {M r : ℝ} (hm : 0 < M) (hr : 0 < r) (h g a : ℕ) (hh : (h:ℝ) ≤ M)
    (hg : 0 < g) (ha : 0 < a) (W : ℝ → ℂ) (hs : ∀ x ∉ Icc (M/2) (4*M), W x=0) :
    continuousRadialCore W h g a r = fun x => W x*coreProfile (radialCoreParameter h g a r M) (x/M) := by
  funext x
  by_cases hx : x ∈ Icc (M/2) (4*M)
  · have ht : x/M ∈ Icc (1/2:ℝ) 4 :=
      ⟨(le_div_iff₀ hm).mpr (by linarith [hx.1]),(div_le_iff₀ hm).mpr (by linarith [hx.2])⟩
    have he := (real_core_profile h g a r hm hh hg ha hr ht).eq_of_nhds
    rw [show M*(x/M)=x by field_simp] at he
    dsimp only [continuousRadialCore,longitudinal,radialCoreParameter]
    rw [← he,Complex.ofReal_mul]
    ring
  · simp [continuousRadialCore,longitudinal,hs x hx]
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary Filter
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 650000 in
theorem rectangle_swap (f : ℝ → ℝ → ℂ) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hc : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ r in c..d, f x r) = ∫ r in c..d, ∫ x in a..b, f x r := by
  have hi : IntegrableOn (Function.uncurry f) (Ioc a b ×ˢ Ioc c d) volume :=
    (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hprod : Integrable (Function.uncurry f) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    simpa only [IntegrableOn,Measure.volume_eq_prod,Measure.prod_restrict] using hi
  simp only [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd]
  exact integral_integral_swap hprod

set_option maxHeartbeats 650000 in
theorem actual_boundary_swap (W : ℝ → ℂ) (hW : ContDiff ℝ 2 W) (h g a : ℕ) [NeZero a]
    (hg : 0 < g) {M R : ℝ} (hM : 0 < M) (hR : 0 < R) (k l : ℤ) :
    let J (x r : ℝ) := radialBoundary W h g a R x r * eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ))
    (∫ x in M/2..4*M, ∫ r in R/2..4*R, J x r) = ∫ r in R/2..4*R, ∫ x in M/2..4*M,J x r := by
  intro J
  let X (x : ℝ) := max x (M/2)
  let S (r : ℝ) := max r (R/2)
  have hX : Continuous X := continuous_id.max continuous_const
  have hS : Continuous S := continuous_id.max continuous_const
  have hx (x : ℝ) : 0 < X x := (by linarith : 0 < M/2).trans_le (le_max_right ..)
  have hs (r : ℝ) : 0 < S r := (by linarith : 0 < R/2).trans_le (le_max_right ..)
  have hx' (x : ℝ) : 0 < X x+h := by linarith [hx x,Nat.cast_nonneg (α:=ℝ) h]
  have ha := Nat.pos_of_neZero a
  let y (x : ℝ) := Real.log (((g:ℝ)*a)^2/(X x+h))
  let L (x : ℝ) := Real.log (((g:ℝ)*R)^2/X x)
  have hy : Continuous y := (continuous_const.div (hX.add continuous_const) (fun x => (hx' x).ne')).log (fun x => (div_pos (by positivity) (hx' x)).ne')
  have hL : Continuous L := (continuous_const.div hX (fun x => (hx x).ne')).log (fun x => (div_pos (by positivity) (hx x)).ne')
  have hc : Continuous (fun x => longitudinal W h g a (X x)) :=
    (hW.continuous.comp hX).mul (Complex.continuous_ofReal.comp (w0_contDiff.continuous.comp hy))
  have hd : Continuous (fun x => deriv (longitudinal W h g a) (X x)) := by
    simp_rw [longitudinal_deriv_formula W (hW.of_le (by norm_num)) h g a hg ha (hx _)]
    exact ((hW.continuous_deriv (by norm_num)).comp hX |>.mul (Complex.continuous_ofReal.comp (w0_contDiff.continuous.comp hy))).sub
      (((hW.continuous.comp hX).div (Complex.continuous_ofReal.comp (hX.add continuous_const))
        (fun x => Complex.ofReal_ne_zero.mpr (hx' x).ne')).mul
        (Complex.continuous_ofReal.comp ((contDiff_infty_iff_deriv.mp w0_contDiff).2.continuous.comp hy)))
  have hQ : Continuous (fun p : ℝ × ℝ => radialBoundary W h g a R (X p.1) p.2) := by
    have hm : Continuous (fun p : ℝ × ℝ => (L p.1,p.2/R)) := (hL.comp continuous_fst).prodMk (continuous_snd.div_const _)
    have h₀ := (logWindow_joint radialTest_smooth radialTest_support w0_contDiff).continuous.comp (f:=fun p : ℝ × ℝ => (L p.1,p.2/R)) hm
    have h₁ := (logWindow_joint radialTest_smooth radialTest_support (contDiff_infty_iff_deriv.mp w0_contDiff).2).continuous.comp hm
    exact ((hd.comp continuous_fst).mul h₀).sub (((hc.div (Complex.continuous_ofReal.comp hX)
      (fun x => Complex.ofReal_ne_zero.mpr (hx x).ne')).comp continuous_fst).mul h₁)
  let F (x r : ℝ) := radialBoundary W h g a R (X x) r * eC ((-(k:ℝ)*X x/((g:ℝ)*a))/S r+(l:ℝ)*r/(a:ℝ))
  have hF : Continuous (Function.uncurry F) := by
    have he : Continuous (fun p : ℝ × ℝ => (-(k:ℝ)*X p.1/((g:ℝ)*a))/S p.2+(l:ℝ)*p.2/(a:ℝ)) :=
      ((((continuous_const.mul (hX.comp continuous_fst)).div_const _).div (hS.comp continuous_snd)
        (fun p => (hs p.2).ne'))).add ((continuous_const.mul continuous_snd).div_const _)
    exact hQ.mul (((continuous_const.mul (Complex.continuous_ofReal.comp he)).mul continuous_const).cexp)

  apply rectangle_swap J (by linarith) (by linarith)
  apply hF.continuousOn.congr
  intro p hp
  change J p.1 p.2 = F p.1 p.2
  simp only [J,F,X,S,max_eq_left hp.1.1,max_eq_left hp.2.1]

set_option maxHeartbeats 650000 in
/-- High longitudinal frequencies are negligible even after selecting
transverse modes. The x phase has no stationary point for fixed r. -/
theorem fixed_real_radius_decay (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h g a : ℕ) (k l : ℤ) (M Δ r R B : ℝ), 1 ≤ Δ → Δ ≤ M → 0 < r → 0 < R →
      0 < g → 0 < a → k ≠ 0 → (h:ℝ) ≤ M → 0 ≤ B → ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W →
      (∀ x ∉ Icc (M/2) (4*M), W x=0) → W =ᶠ[𝓝 (M/2)] 0 → W =ᶠ[𝓝 (4*M)] 0 →
      (∀ i ≤ n+1, ∀ x ∈ Icc (M/2) (4*M), Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
      let q := (g:ℝ)*a*r
      ‖∫ x in M/2..4*M, radialBoundary W h g a R x r * eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ))‖ ≤
        4*M*C*B*(q/(2*Real.pi*Δ*|(k:ℝ)|))^n := by
  obtain ⟨C,hC,H⟩ := scaled_product_budget (n+1)
  refine ⟨C,hC,?_⟩
  intro h g a k l M Δ r R B hΔ hM hr hR hg ha hk hh hB W hW hsupport hleft hright hjet q
  have hm := one_pos.trans_le (hΔ.trans hM)
  have hd := one_pos.trans_le hΔ
  have hq : 0 < q := by dsimp only [q];positivity
  let p := radialCoreParameter h g a r M
  have hp : p ∈ coreParameterBox := ⟨⟨clipShift_mem _,clipShift_mem _⟩,(show 0 ≤ (h:ℝ)/M by positivity),(div_le_one hm).mpr hh⟩
  let G (x : ℝ) := W x*coreProfile p (x/M)
  have hG : ContDiff ℝ ∞ G := hW.mul (coreProfile_smooth.comp
    (f:=fun t : ℝ => (p,t/M)) (contDiff_const.prodMk (contDiff_id.div_const _)))
  have hcore : continuousRadialCore W h g a r = G := radial_core_model hm hr h g a hh hg ha W hsupport
  have zjet (x : ℝ) (he : W =ᶠ[𝓝 x] 0) (i : ℕ) : iteratedDeriv i G x = 0 := by
    have H0 : G =ᶠ[𝓝 x] 0 := by filter_upwards [he] with y hy;change W y*_ = 0;rw [show W y = 0 from hy,zero_mul]
    simpa using H0.iteratedDeriv_eq i
  let w (i : ℕ) := iteratedDeriv (i+1) G
  have htail := progression_fourier_decay (a:=M/2) (b:=4*M) (q:=q) (Δ:=Δ) (W:=C*B) (by linarith) hq hd k hk n w
    (fun i _ x _ => by dsimp only [w];rw [show iteratedDeriv (i+1+1) G = deriv (iteratedDeriv (i+1) G) from iteratedDeriv_succ];exact
      (hG.differentiable_iteratedDeriv (i+1) (by exact_mod_cast ENat.natCast_lt_top (i+1)) x).hasDerivAt)
    (fun i _ => (hG.continuous_iteratedDeriv (i+1) (by exact_mod_cast le_top)).continuousOn)
    (fun i _ => ⟨zjet _ hleft _,zjet _ hright _⟩)
    (fun x hx => by
      apply (le_div_iff₀ (pow_pos hd _)).mpr
      rw [mul_comm]
      apply le_trans _ (H hd hM hB p hp W hW hjet x hx)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΔ (Nat.le_succ n)) (norm_nonneg _))
  let J := ∫ x in M/2..4*M, w 0 x*eC (-((k:ℝ)*x/q))
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq] at htail
  have hj : ‖J‖ ≤ 4*M*C*B*(q/(2*Real.pi*Δ*|(k:ℝ)|))^n := by
    change q⁻¹*‖J‖ ≤ _ at htail
    have ht := mul_le_mul_of_nonneg_left htail hq.le
    rw [← mul_assoc,mul_inv_cancel₀ hq.ne',one_mul] at ht
    apply ht.trans
    have hrw : q * (((4*M-M/2)*(C*B)/q)*(q/(2*Real.pi*Δ*|(k:ℝ)|))^n) =
        ((4*M-M/2)*(C*B))*(q/(2*Real.pi*Δ*|(k:ℝ)|))^n := by field_simp [hq.ne']
    rw [hrw]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc (4*M-M/2)*(C*B) ≤ (4*M)*(C*B) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
         _ = _ := by ring
  have hrad : ‖radialTest (r/R)‖ ≤ 1 := by simpa [radialTest,radialWeight] using radialWeight_norm_le 0 (r/R)
  have eq : (∫ x in M/2..4*M, radialBoundary W h g a R x r * eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ))) =
      (radialTest (r/R)* eC ((l:ℝ)*r/(a:ℝ)))*J := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr;intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    dsimp only
    rw [boundary_as_core_deriv W (hW.of_le (by norm_num)) h g a hg ha hr hR (show 0 < x by linarith [hx.1]),hcore]
    rw [show (-(k:ℝ)*x/((g:ℝ)*a))/r = -((k:ℝ)*x/q) by dsimp [q];ring]
    rw [show ∀ u v, eC (u+v)=eC u*eC v from fun u v => by unfold eC;rw [← Complex.exp_add];congr 1;push_cast;ring]
    dsimp only [w,Nat.zero_add,J];rw [iteratedDeriv_one];ring
  rw [eq,norm_mul,norm_mul,norm_eC,mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) hrad).trans hj
end
end DiAdditiveResearch.Arithmetic
end
