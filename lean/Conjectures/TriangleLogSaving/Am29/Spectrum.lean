import Conjectures.TriangleLogSaving.Am29.Support
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-
Dyadic frequency attenuation and weighted log-interval covering. The
registered AM110a finite zero-cluster theorem controls each ordinate slab;
all coefficients and remainders are bounded explicitly in this file.
-/

namespace LogMoment
open Finset MeasureTheory LogPair
open scoped ComplexConjugate
noncomputable section

def waveC (S : Finset ℝ) (b : ℝ→ℂ) (x : ℝ) : ℂ :=
  ∑ y∈S, b y*osc y x

def coeff (b : ℝ→ℂ) (y z : ℝ) : ℂ := b y * conj (b z)

theorem norm_osc (d v : ℝ) : ‖osc d v‖=1 := by
  rw [osc,Complex.norm_exp]
  simp [Complex.mul_re]

theorem cont_waveC (S : Finset ℝ) (b : ℝ→ℂ) : Continuous (waveC S b) := by
  unfold waveC
  apply continuous_finsetSum S
  intro y _
  have h : Continuous (osc y) := by
    unfold osc
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  exact continuous_const.mul h

theorem waveC_mul_conj (S : Finset ℝ) (b : ℝ→ℂ) (u : ℝ) :
    waveC S b u * conj (waveC S b u) =
      ∑ y∈S, ∑ z∈S, coeff b y z*osc (y-z) u := by
  unfold waveC
  rw [map_sum]
  simp_rw [map_mul,sum_mul,mul_sum,osc_conj,coeff,←osc_sub]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem coeff_pulse_integral (S : Finset ℝ) (b : ℝ→ℂ) {L : ℝ} (hL : 0<L) (c : ℝ) :
    Integrable (fun u => pulse (1/L) c u * ‖waveC S b u‖^2) ∧
    (∫ u : ℝ, pulse (1/L) c u * ‖waveC S b u‖^2) ≤
       2*L*Q S (fun y => ‖b y‖) L := by
  let a := 1/L
  have ha : 0<a := by dsimp [a]; positivity
  let f := fun u : ℝ => ∑ y∈S, ∑ z∈S, coeff b y z * ((pulse a c u:ℂ)*osc (y-z) u)
  have hi (y z : ℝ) : Integrable (fun u : ℝ => coeff b y z * ((pulse a c u:ℂ)*osc (y-z) u)) :=
    (laplace_osc a (y-z) c ha).1.const_mul _
  have h₀ : Integrable f :=
    integrable_finsetSum S (fun y _ => integrable_finsetSum S (fun z _ => hi y z))
  have hF (u : ℝ) : f u = (pulse a c u:ℂ)*(waveC S b u * conj (waveC S b u)) := by
    rw [waveC_mul_conj,mul_sum]
    apply sum_congr rfl
    intro y _
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    ring
  have hf (u : ℝ) : (f u).re=pulse a c u*‖waveC S b u‖^2 := by
    rw [hF,Complex.mul_conj,←Complex.sq_norm,←Complex.ofReal_mul,Complex.ofReal_re]
  constructor
  · have he (u : ℝ) : RCLike.re (f u)=pulse (1/L) c u*‖waveC S b u‖^2 := hf u
    simpa only [he] using h₀.re
  have hInt : (∫ u : ℝ, f u) = ∑ y∈S, ∑ z∈S,
      coeff b y z*((lor a (y-z):ℂ)*osc (y-z) c) := by
    unfold f
    rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun z _ => hi y z))]
    apply sum_congr rfl
    intro y _
    rw [integral_finsetSum _ (fun z _ => hi y z)]
    apply sum_congr rfl
    intro z _
    rw [integral_const_mul,(laplace_osc a (y-z) c ha).2]
  calc
    _ = (∫ u : ℝ, f u).re := by
      change (∫ u, pulse (1/L) c u*‖waveC S b u‖^2) = RCLike.re (∫ u, f u)
      rw [←integral_re h₀]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun u => (hf u).symm))
    _ ≤ 2*L*Q S (fun y => ‖b y‖) L := by
      rw [hInt,Complex.re_sum,Q,mul_sum]
      apply sum_le_sum
      intro y _
      rw [Complex.re_sum,mul_sum]
      apply sum_le_sum
      intro z _
      let v := coeff b y z*((lor a (y-z):ℂ)*osc (y-z) c)
      change v.re≤_
      refine (Complex.re_le_norm v).trans_eq ?_
      have hLor : 0≤lor a (y-z) := by unfold lor; positivity
      dsimp only [v]
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hLor,norm_osc,mul_one,
        coeff,norm_mul,Complex.norm_conj]
      rw [show lor a (y-z)=2*L/(1+(L*(y-z))^2) from lor_scale _ _ hL]
      ring

theorem log_box (S : Finset ℝ) (b : ℝ→ℂ) {L c d : ℝ} (hL : 0<L) (hW : d≤c+L) :
    (∫ u in Set.Icc c d, ‖waveC S b u‖^2) ≤
      24*L*Jtotal*near S (fun y => ‖b y‖) (1/L) := by
  have h₀ := coeff_pulse_integral S b hL c
  let g := fun u => pulse (1/L) c u*‖waveC S b u‖^2
  have hI : Integrable g := h₀.1
  have hg : ∀ u, 0≤g u := fun u => mul_nonneg (cps_nn _ _ _) (sq_nonneg _)
  have hi₁ : IntegrableOn (fun u => ‖waveC S b u‖^2) (Set.Icc c d) :=
    ((cont_waveC S b).norm.pow 2).integrableOn_Icc
  have hi₂ : IntegrableOn (fun u => 3*g u) (Set.Icc c d) :=
    hI.integrableOn.const_mul 3
  have hP (u : ℝ) (hu : u∈Set.Icc c d) : (1/3:ℝ)≤pulse (1/L) c u := by
    unfold pulse
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
    have h₁ : (u-c)/L≤1 := (div_le_one hL).mpr (by linarith only [hu.2,hW])
    have h₂ : (-1:ℝ)≤-(1/L)*(u-c) := by rw [neg_mul,mul_comm,←mul_div_assoc,mul_one];linarith only [h₁]
    have h₃ : (1/3:ℝ)≤Real.exp (-1) := by
      rw [Real.exp_neg,one_div]
      exact inv_anti₀ (Real.exp_pos _) Real.exp_one_lt_three.le
    exact h₃.trans (Real.exp_le_exp.mpr h₂)
  have hA := setIntegral_mono_on hi₁ hi₂ measurableSet_Icc
    (fun u hu => by
      have hh := mul_le_mul_of_nonneg_right (hP u hu) (sq_nonneg ‖waveC S b u‖)
      change ‖waveC S b u‖^2≤3*g u
      dsimp [g]
      linarith only [hh])
  rw [integral_const_mul] at hA
  have hB := integral_mono_measure (Measure.restrict_le_self (s:=Set.Icc c d))
    (Filter.Eventually.of_forall hg) hI
  have hQ := Q_near (Γ:=S) (m:=fun y => ‖b y‖) hL (fun _ _ => norm_nonneg _)
  calc
    _ ≤ 3*(∫ u in Set.Icc c d, g u) := hA
    _ ≤ 3*(∫ u, g u) := mul_le_mul_of_nonneg_left hB (by norm_num)
    _ ≤ 3*(2*L*Q S (fun y => ‖b y‖) L) :=
      mul_le_mul_of_nonneg_left h₀.2 (by norm_num)
    _ = (3*(2*L))*Q S (fun y => ‖b y‖) L := by ring
    _ ≤ (3*(2*L))*(4*Jtotal*near S (fun y => ‖b y‖) (1/L)) :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = _ := by ring

end
end LogMoment

namespace LogMoment
open StepVariance CutAvg Finset
noncomputable section

def derivSpec (S : Finset ℝ) (x : ℝ) : ℂ :=
  ∑ y∈S, (ord y:ℂ)*(x:ℂ)^(point y-1)

def logCoe (T : ℝ) (y : ℝ) : ℂ := ((T:ℂ)*(ord y:ℂ))/point y

def plainCoe (y : ℝ) : ℂ := ord y

def slab (S : Finset ℝ) (k : ℕ) : Finset ℝ :=
  S.filter (fun y => (k=0 ∨ (2:ℝ)^k<y) ∧ y≤(2:ℝ)^(k+1))

theorem point_ne (y : ℝ) : point y≠0 := by
  intro h
  have he := congrArg Complex.re h
  norm_num [point,Complex.mul_re] at he

theorem spec_smooth (S : Finset ℝ) : smooth (fun x => spec x S) (derivSpec S) := by
  intro t ht
  unfold spec derivSpec
  apply HasDerivAt.fun_sum
  intro y _
  have h := ((hasDerivAt_ofReal_cpow_const ht.ne' (point_ne y)).const_mul (ord y:ℂ)).div_const (point y)
  apply h.congr_deriv
  have hne := point_ne y
  field_simp [hne]

theorem derivSpec_regular (S : Finset ℝ) : regular (derivSpec S) := by
  intro t ht
  unfold derivSpec
  fun_prop (disch := exact Complex.ofReal_mem_slitPlane.mpr ht)

theorem spec_regular (S : Finset ℝ) : regular (fun t => spec t S) :=
  fun t ht => (spec_smooth S t ht).continuousAt

theorem spec_wave (S : Finset ℝ) {T t : ℝ} (hT : 0<T) (ht : 0<t) :
    spec t S = ((Real.sqrt t:ℂ)/(T:ℂ))*waveC S (logCoe T) (Real.log t) := by
  rw [spec,waveC,mul_sum]
  apply sum_congr rfl
  intro y _
  have hT' : (T:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hT.ne'
  rw [point_pow ht]
  unfold LogPair.osc logCoe CutAvg.e
  field_simp

theorem deriv_wave (S : Finset ℝ) {t : ℝ} (ht : 0<t) :
    derivSpec S t = ((Real.sqrt t:ℂ)/(t:ℂ))*waveC S plainCoe (Real.log t) := by
  rw [derivSpec,waveC,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr ht.ne'),Complex.cpow_one,point_pow ht]
  unfold LogPair.osc plainCoe CutAvg.e
  rw [mul_comm Complex.I]
  ring

theorem coeff_dominates {S : Finset ℝ} {k : ℕ} {y : ℝ} (hy : y∈slab S k) :
    ‖logCoe ((2:ℝ)^k) y‖≤2*(ord y:ℝ) := by
  unfold logCoe
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),Complex.norm_natCast]
  have hP : 0<‖point y‖ := norm_pos_iff.mpr (point_ne y)
  rw [div_le_iff₀ hP]
  have hp' : (2:ℝ)^k≤2*‖point y‖ := by
    by_cases hk : k=0
    · subst k
      have h := Complex.abs_re_le_norm (point y)
      have hRe : (point y).re=1/2 := by norm_num [point,Complex.mul_re]
      rw [hRe,abs_of_nonneg (by norm_num)] at h
      simp only [pow_zero]
      linarith only [h]
    · have h := (mem_filter.mp hy).2.1.resolve_left hk
      have hIm : (point y).im=y := by norm_num [point,Complex.mul_im]
      have h' := Complex.abs_im_le_norm (point y)
      rw [hIm,abs_of_pos (lt_trans (by positivity) h)] at h'
      linarith only [h,h',hP]
  have hh := mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α:=ℝ) (ord y))
  nlinarith only [hh]

theorem slab_trunc (S : Finset ℝ) (k : ℕ) (hk : 1≤k) (t : ℝ) :
    spec t (S.filter (fun y => y≤(2:ℝ)^k)) =
      ∑ i∈range k, spec t (slab S i) := by
  induction k, hk using Nat.le_induction with
  | base => simp [slab]
  | succ j hj ih =>
    rw [sum_range_succ,←ih]
    unfold spec
    rw [←sum_union]
    · congr 1
      ext y
      simp only [slab,mem_filter,mem_union]
      have h : (2:ℝ)^j≤2^(j+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      constructor
      · rintro ⟨hs,hy⟩
        by_cases hY : y≤(2:ℝ)^j
        · exact Or.inl ⟨hs,hY⟩
        · exact Or.inr ⟨hs,Or.inr (lt_of_not_ge hY),hy⟩
      · rintro (⟨hs,hy⟩|⟨hs,_,hy⟩)
        · exact ⟨hs,hy.trans h⟩
        · exact ⟨hs,hy⟩
    · apply disjoint_left.mpr
      intro y h₁ h₂
      have hl := (mem_filter.mp h₁).2
      have hh := (mem_filter.mp h₂).2.1.resolve_left (by omega)
      exact (not_lt_of_ge hl) hh

end
end LogMoment

namespace LogMoment
open StepVariance CutAvg MeasureTheory
open scoped Interval
noncomputable section

def logArea (S : Finset ℝ) (b : ℝ→ℂ) (M : ℝ) : ℝ :=
  ∫ u in Set.Icc (Real.log M) (Real.log (8*M)), ‖waveC S b u‖^2

theorem logArea_nonneg (S : Finset ℝ) (b : ℝ→ℂ) (M : ℝ) : 0≤logArea S b M :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem area_log_subst {f : ℝ→ℂ} (hf : regular f) {a b : ℝ}
    (ha : 0<a) (hab : a≤b) :
    sqArea f a b = ∫ u in Set.Icc (Real.log a) (Real.log b),
      ‖f (Real.exp u)‖^2 * Real.exp u := by
  let l := Real.log a
  let r := Real.log b
  have hr := ha.trans_le hab
  have hlr : l ≤ r := Real.log_le_log ha hab
  have hC : ContinuousOn (fun x => ‖f x‖^2) (Real.exp '' [[l,r]]) := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := hx
    exact ((hf _ (Real.exp_pos u)).norm.pow 2).continuousWithinAt
  have h := intervalIntegral.integral_comp_mul_deriv' (a:=l) (b:=r)
    (f:=Real.exp) (f':=Real.exp) (g:=fun x => ‖f x‖^2)
    (fun u _ => Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn hC
  rw [show Real.exp l=a from Real.exp_log ha,show Real.exp r=b from Real.exp_log hr] at h
  simpa only [sqArea,Function.comp_apply,intervalIntegral.integral_of_le hlr,
    integral_Icc_eq_integral_Ioc] using h.symm

theorem area_deriv (S : Finset ℝ) {M : ℝ} (hM : 0<M) :
    sqArea (derivSpec S) M (8*M) = logArea S plainCoe M := by
  rw [area_log_subst (derivSpec_regular S) hM (by linarith)]
  unfold logArea
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  change ‖derivSpec S (Real.exp u)‖^2 * Real.exp u = ‖waveC S plainCoe u‖^2
  rw [deriv_wave S (Real.exp_pos u),norm_mul,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg (Real.exp_pos u).le,
    mul_pow,div_pow,Real.sq_sqrt (Real.exp_pos u).le,Real.log_exp]
  field_simp

theorem area_spec (S : Finset ℝ) {M T : ℝ} (hM : 0<M) (hT : 0<T) :
    sqArea (fun x => spec x S) M (8*M) ≤ (64*M^2/T^2)*logArea S (logCoe T) M := by
  rw [area_log_subst (spec_regular S) hM (by linarith),logArea,←integral_const_mul]
  let l := Real.log M
  let r := Real.log (8*M)
  have hc : ContinuousOn (fun u => ‖spec (Real.exp u) S‖^2 * Real.exp u) (Set.Icc l r) := by
    intro u _
    exact ((((spec_regular S _ (Real.exp_pos u)).norm.pow 2).comp
      Real.continuous_exp.continuousAt).mul Real.continuous_exp.continuousAt).continuousWithinAt
  refine setIntegral_mono_on hc.integrableOn_Icc
    ((((cont_waveC S (logCoe T)).norm.pow 2).const_mul (64*M^2/T^2)).integrableOn_Icc)
    measurableSet_Icc ?_
  intro u hu
  have h₁ : Real.exp u≤8*M := (Real.exp_le_exp.mpr hu.2).trans_eq (Real.exp_log (by positivity))
  have h₂ : (Real.exp u)^2≤64*M^2 := by
    have hh := pow_le_pow_left₀ (Real.exp_pos u).le h₁ 2
    linarith only [hh]
  rw [spec_wave S hT (Real.exp_pos u),norm_mul,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg hT.le,
    mul_pow,div_pow,Real.sq_sqrt (Real.exp_pos u).le,Real.log_exp]
  calc
    _ = ((Real.exp u)^2/T^2)*‖waveC S (logCoe T) u‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₂ (by positivity)) (sq_nonneg _)

end
end LogMoment

namespace LogMoment
open LogPair MeasureTheory Finset
noncomputable section

theorem ord_cast_eq (y : ℝ) : (CutAvg.ord y:ℝ)=mulZ y := rfl

theorem count_eq (rh : RiemannHypothesis) (T : ℝ) :
    mass (CutAvg.positiveOrdinates rh T) mulZ =
      AnalyticNumberTheory.RiemannZeta.zeroCountUpTo T := by
  have he : CutAvg.positiveOrdinates rh T = AM110Seed.positiveOrdinates rh T := by
    ext y
    rw [CutAvg.positiveOrdinates_spec,AM110Seed.positiveOrdinates_spec]
    have h : CutAvg.ord y = AM110Seed.ord y := by
      rw [CutAvg.ord,AM110Seed.ord,CutAvg.point,AM110Seed.critPt,mul_comm Complex.I]
    rw [h]
  rw [he,←AM110Proof.ordinates_mass rh T]
  apply sum_congr rfl
  intro y _
  rw [mulZ,AM110Seed.ord,AM110Seed.critPt,mul_comm Complex.I]

theorem near_dominated {S Γ : Finset ℝ} (hS : S⊆Γ) {b : ℝ→ℂ}
    (hb : ∀ y∈S, ‖b y‖≤2*mulZ y) (D : ℝ) :
    near S (fun y => ‖b y‖) D ≤ 4*near Γ mulZ D := by
  have hh (y z : ℝ) (hy : y∈S) (hz : z∈S) :
      ‖b y‖*‖b z‖ ≤ 4*(mulZ y*mulZ z) := by
    have h := mul_le_mul (hb y hy) (hb z hz) (norm_nonneg _) (by positivity [mulZ_nn y])
    linarith only [h]
  calc
    near S (fun y => ‖b y‖) D ≤ 4*near S mulZ D := by
      unfold near
      rw [mul_sum]
      apply sum_le_sum
      intro y hy
      rw [mul_sum]
      apply sum_le_sum
      intro z hz
      split_ifs
      · exact hh y z hy hz
      · norm_num
    _ ≤ 4*near Γ mulZ D := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold near
      refine (sum_le_sum_of_subset_of_nonneg hS (f:=fun y => ∑ z∈S,
        if |y-z|≤D then mulZ y*mulZ z else 0) (fun y _ _ => sum_nonneg fun z _ => ?_)).trans ?_
      · split_ifs <;> positivity [mulZ_nn y,mulZ_nn z]
      · apply sum_le_sum
        intro y _
        exact sum_le_sum_of_subset_of_nonneg hS (fun z _ _ => by
          split_ifs <;> positivity [mulZ_nn y,mulZ_nn z])

theorem ordinate_log_area (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0<C ∧ ∀ {T : ℝ}, 1≤T → ∀ {L c d : ℝ}, 1≤L →
      Real.log (max 20 (2*T))≤L → d≤c+L →
      ∀ S : Finset ℝ, S⊆CutAvg.positiveOrdinates rh (2*T) →
      ∀ b : ℝ→ℂ, (∀ y∈S, ‖b y‖≤2*mulZ y) →
      (∫ u in Set.Icc c d, ‖waveC S b u‖^2) ≤ C*L*T*Real.log (20*T) := by
  obtain ⟨P,hP,hNear⟩ := Conjectures.TriangleLogSaving.Am110a rh
  obtain ⟨B,hB,hCount⟩ := AM110Proof.count_upper
  refine ⟨3840*(Jtotal+1)*P*B,by positivity [Jtotal_nn],?_⟩
  intro T hT L c d hL hLT hwidth S hS b hb
  let H := max 20 (2*T)
  have hH : 20≤H := le_max_left _ _
  obtain ⟨Γ,hΓ,hPairs⟩ := hNear H hH
  have hEq : Γ = CutAvg.positiveOrdinates rh H := by
    ext y
    simpa only [CutAvg.positiveOrdinates_spec,CutAvg.ord,CutAvg.point] using hΓ y
  have hSub : S⊆Γ := by
    rw [hEq]
    intro y hy
    have he := (CutAvg.positiveOrdinates_spec rh _ y).mp (hS hy)
    exact (CutAvg.positiveOrdinates_spec rh _ y).mpr ⟨⟨he.1.1,he.1.2.trans (le_max_right _ _)⟩,he.2⟩
  have hLp : 0<L := zero_lt_one.trans_le hL
  have hD : 1/L≤2 := ((div_le_iff₀ hLp).mpr (by linarith only [hL]))
  have hdp : 0≤1/L := by positivity
  have hn : near Γ mulZ (1/L) ≤ P*(1+(1/L)*Real.log H)*mass Γ mulZ := hPairs (1/L) hdp hD
  have hLT' : (1/L)*Real.log H≤1 := by
    rw [mul_comm,←div_eq_mul_one_div,div_le_one hLp]
    exact hLT
  have hm : 0≤mass Γ mulZ := sum_nonneg fun y _ => mulZ_nn y
  have hPair : near Γ mulZ (1/L) ≤ 2*P*mass Γ mulZ := by
    exact hn.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hLT',hP]) hm)
  have hHa : H≤20*T := max_le (by linarith only [hT]) (by linarith only [hT])
  have hHL := Real.log_le_log (by linarith only [hH]) hHa
  have hlogH : 0≤Real.log H := Real.log_nonneg (by linarith only [hH])
  have hma : mass Γ mulZ≤B*(20*T)*Real.log (20*T) := by
    rw [hEq,count_eq rh H]
    refine (hCount H (by linarith only [hH])).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hHa hB.le) hHL hlogH (by positivity)
  have hB' : (∫ u in Set.Icc c d, ‖waveC S b u‖^2) ≤
      24*L*Jtotal*(4*(2*P*(B*(20*T)*Real.log (20*T)))) := by
    apply (log_box S b hLp hwidth).trans
    exact mul_le_mul_of_nonneg_left ((near_dominated hSub hb _).trans
      (mul_le_mul_of_nonneg_left (hPair.trans (mul_le_mul_of_nonneg_left hma (by positivity)))
      (by norm_num))) (by positivity [Jtotal_nn])
  apply hB'.trans
  have hJ := mul_le_mul_of_nonneg_right
    (show Jtotal≤Jtotal+1 by linarith) (show 0≤3840*P*B*L*T*Real.log (20*T) by
      have hT' : (1:ℝ)≤20*T := by linarith only [hT]
      positivity [Real.log_nonneg hT'])
  linarith only [hJ]

end
end LogMoment

namespace LogMoment
open StepVariance CutAvg Finset
noncomputable section

def slabEnergy (S : Finset ℝ) (M h : ℕ) : ℝ :=
  ∑ x∈Ico (2*M) (4*M), ‖spec x S-spec (x-h:ℕ) S‖^2

def logSlab (S : Finset ℝ) (M T : ℝ) : ℝ :=
  logArea S plainCoe M + logArea S (logCoe T) M

theorem logSlab_nonneg (S : Finset ℝ) (M T : ℝ) : 0≤logSlab S M T := by
  exact add_nonneg (logArea_nonneg _ _ _) (logArea_nonneg _ _ _)

theorem slab_energy (S : Finset ℝ) {i k j : ℕ} (hij : i≤j) (hkj : k≤j+2) :
    slabEnergy S (2^j) (2^i) / ((2:ℝ)^j*2^i*gWeight i k j) ≤
      512/(2:ℝ)^k * (2/3:ℝ)^indexGap (i+k) j * logSlab S (2^j) (2^k) := by
  let M : ℝ := 2^j
  let T : ℝ := 2^k
  let h : ℝ := 2^i
  let w := gWeight i k j
  let A := logSlab S M T
  have hM : 0<M := by dsimp [M]; positivity
  have hT : 0<T := by dsimp [T]; positivity
  have hh : 0<h := by dsimp [h]; positivity
  have hw : 0<w := gWeight_pos _ _ _
  have hA : 0≤A := logSlab_nonneg _ _ _
  have hNat : (2:ℕ)^i≤2^j := Nat.pow_le_pow_right (by norm_num) hij
  have hT' : T≤4*M := by
    have q : (2:ℝ)^k≤2^(j+2) := pow_le_pow_right₀ (by norm_num) hkj
    rw [pow_add] at q
    dsimp [T,M]
    linarith only [q]
  have hV : sqArea (derivSpec S) M (8*M) ≤ A := by
    rw [area_deriv S hM]
    exact le_add_of_nonneg_right (logArea_nonneg _ _ _)
  have hLow : slabEnergy S (2^j) (2^i) ≤ 2*h^2*A := by
    have q := backward_diff (spec_smooth S) (derivSpec_regular S)
      (show 0<(2:ℕ)^j by positivity) hNat
    have q' : slabEnergy S (2^j) (2^i) ≤ 2*h^2*sqArea (derivSpec S) M (8*M) := by
      simpa only [slabEnergy,Nat.cast_pow,Nat.cast_ofNat,M,h] using q
    exact q'.trans (mul_le_mul_of_nonneg_left hV (by positivity))
  have hHigh : slabEnergy S (2^j) (2^i) ≤ 512*(M^2/T^2)*A := by
    have q := backward_samp (spec_smooth S) (derivSpec_regular S)
      (show 0<(2:ℕ)^j by positivity) hNat
    have q' : slabEnergy S (2^j) (2^i) ≤
        8*(sqArea (fun x => spec x S) M (4*M)+sqArea (derivSpec S) M (4*M)) := by
      simpa only [slabEnergy,Nat.cast_pow,Nat.cast_ofNat,M] using q
    have hFs := (area_mono (spec_regular S) hM le_rfl (by linarith : M≤4*M)
      (by linarith : 4*M≤8*M)).trans (area_spec S hM hT)
    have hVs := (area_mono (derivSpec_regular S) hM le_rfl (by linarith : M≤4*M)
      (by linarith : 4*M≤8*M)).trans_eq (area_deriv S hM)
    have hPf : 1 ≤ 64*M^2/T^2 := by
      rw [le_div_iff₀ (by positivity)]
      have z := pow_le_pow_left₀ hT.le hT' 2
      nlinarith only [z]
    have qV := hVs.trans (le_mul_of_one_le_left (logArea_nonneg S plainCoe M) hPf)
    unfold A logSlab
    calc
      _ ≤ _ := q'
      _ ≤ 8*((64*M^2/T^2)*logArea S (logCoe T) M+
          (64*M^2/T^2)*logArea S plainCoe M) := by linarith only [hFs,qV]
      _ = _ := by ring
  have hW := gWeight_damp i k j
  change min (h*T/M) (M/(h*T)) / w = _ at hW
  rw [←hW]
  change slabEnergy S (2^j) (2^i)/(M*h*w) ≤ 512/T*(min (h*T/M) (M/(h*T))/w)*A
  by_cases H : h*T/M≤M/(h*T)
  · rw [min_eq_left H]
    refine (div_le_div_of_nonneg_right hLow (by positivity)).trans ?_
    calc
      _ = 2/T*(h*T/M/w)*A := by field_simp
      _ ≤ _ := by gcongr; norm_num
  · rw [min_eq_right (le_of_not_ge H)]
    refine (div_le_div_of_nonneg_right hHigh (by positivity)).trans_eq ?_
    field_simp

end
end LogMoment

namespace LogMoment
open MeasureTheory Finset LogPair
noncomputable section

theorem logCover (S : Finset ℝ) (b : ℝ→ℂ) (K : ℕ) :
    (∑ j∈range K, logArea S b (2^j)) ≤
      3*∫ u in Set.Icc 0 ((K+2:ℕ)*Real.log 2), ‖waveC S b u‖^2 := by
  let g := fun u => ‖waveC S b u‖^2
  let a := fun j : ℕ => (j:ℝ)*Real.log 2
  have hc : Continuous g := (cont_waveC S b).norm.pow 2
  have hm : Monotone a := fun i j hij => mul_le_mul_of_nonneg_right
    (by exact_mod_cast hij) (Real.log_nonneg (by norm_num))
  have hEq (j : ℕ) : logArea S b (2^j) =
      ∑ r∈range 3, ∫ u in a (j+r)..a (j+r+1), g u := by
    have h₀ : Real.log ((2:ℝ)^j)=a j := Real.log_pow _ _
    have h₁ : Real.log (8*(2:ℝ)^j)=a (j+3) := by
      rw [show 8*(2:ℝ)^j = 2^(j+3) by rw [pow_add];ring,Real.log_pow]
    rw [logArea,h₀,h₁,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (hm (by omega : j≤j+3))]
    have h := intervalIntegral.sum_integral_adjacent_intervals (a:=fun r => a (j+r)) (n:=3)
      (f:=g) (μ:=volume) (fun r _ => hc.intervalIntegrable _ _)
    simpa only [Nat.add_zero,Nat.add_assoc] using h.symm
  rw [sum_congr rfl (fun j _ => hEq j),sum_comm]
  have hA (r : ℕ) (hr : r∈range 3) :
      (∑ j∈range K, ∫ u in a (j+r)..a (j+r+1), g u) ≤
      ∫ u in Set.Icc 0 ((K+2:ℕ)*Real.log 2), g u := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a:=fun j => a (j+r)) (n:=K)
      (f:=g) (μ:=volume) (fun j _ => hc.intervalIntegrable _ _)
    simp_rw [show ∀ k : ℕ, k+1+r=k+r+1 by intro; omega] at h
    rw [h,zero_add]
    have hr' := mem_range.mp hr
    have hsub : Set.Icc (a r) (a (K+r)) ⊆ Set.Icc 0 (a (K+2)) :=
      Set.Icc_subset_Icc (by change 0≤a r; dsimp [a]; positivity)
        (hm (by omega))
    rw [intervalIntegral.integral_of_le (hm (by omega : r≤K+r)),←integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hc.integrableOn_Icc (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall hsub)
  refine (sum_le_sum hA).trans_eq ?_
  simp [g]

theorem slab_log_total (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0<C ∧ ∀ K : ℕ, ∀ G : Finset ℝ,
      G⊆CutAvg.positiveOrdinates rh ((2:ℝ)^(K+2)) →
      (∑ k∈range (K+2), (∑ j∈range K, (logArea (slab G k) plainCoe (2^j) +
        logArea (slab G k) (logCoe ((2:ℝ)^k)) (2^j)))/(2:ℝ)^k) ≤
      C*(K+10:ℝ)^3 := by
  obtain ⟨C,hC,hA⟩ := ordinate_log_area rh
  refine ⟨6*C,by positivity,?_⟩
  intro K G hG
  let L : ℝ := (K+10)*Real.log 2
  have hlog2 : (1:ℝ)/2≤Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2' : Real.log 2≤1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hL : 1≤L := by
    have h₁ := mul_le_mul_of_nonneg_left hlog2 (show 0≤(K+10:ℝ) by positivity)
    dsimp [L]
    nlinarith only [h₁,Nat.cast_nonneg (α:=ℝ) K]
  have hL' : L≤(K+10:ℝ) := by
    simpa only [L,mul_one] using mul_le_mul_of_nonneg_left hlog2' (show 0≤(K+10:ℝ) by positivity)
  have hx : ((K+2:ℕ)*Real.log 2:ℝ)≤0+L := by
    push_cast
    dsimp [L]
    linarith only [hlog2]
  have lim (k : ℕ) :
      Real.log (20*(2:ℝ)^k)≤(k+5:ℝ)*Real.log 2 := by
    have he : Real.log ((2:ℝ)^(k+5)) = (k+5:ℝ)*Real.log 2 := by
      rw [Real.log_pow]; push_cast; rfl
    apply (Real.log_le_log (by positivity) ?_).trans_eq he
    rw [pow_add]
    norm_num
    linarith only [show 0≤(2:ℝ)^k by positivity]
  have lim' (k : ℕ) (hk : k∈range (K+2)) :
      (k+5:ℝ)*Real.log 2 ≤ L := by
    have hk' : (k:ℝ)≤(K:ℝ)+2 := by exact_mod_cast (mem_range.mp hk).le
    dsimp [L]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk']) (by linarith only [hlog2])
  have bk (k : ℕ) (hk : k∈range (K+2)) (b : ℝ→ℂ)
      (hb : ∀ y∈slab G k, ‖b y‖≤2*mulZ y) :
      (∑ j∈range K, logArea (slab G k) b (2^j)) ≤ 3*C*(K+10:ℝ)^2*2^k := by
    have hTp : (1:ℝ)≤2^k := one_le_pow₀ (by norm_num)
    have hH : max 20 (2*(2:ℝ)^k)≤20*(2:ℝ)^k := max_le
      (by linarith only [hTp]) (by linarith only [hTp])
    have hLT := (Real.log_le_log (show 0<max 20 (2*(2:ℝ)^k) from
      lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hH).trans ((lim k).trans (lim' k hk))
    have hsub : slab G k⊆CutAvg.positiveOrdinates rh (2*(2:ℝ)^k) := by
      intro y hy
      have he := mem_filter.mp hy
      have h := (CutAvg.positiveOrdinates_spec rh _ y).mp (hG he.1)
      exact (CutAvg.positiveOrdinates_spec rh _ y).mpr ⟨⟨h.1.1,by simpa [pow_succ'] using he.2.2⟩,h.2⟩
    have hArea := hA hTp hL hLT hx (slab G k) hsub b hb
    calc
      _ ≤ _ := logCover _ _ _
      _ ≤ 3*(C*L*(2:ℝ)^k*Real.log (20*(2:ℝ)^k)) := mul_le_mul_of_nonneg_left hArea (by norm_num)
      _ ≤ _ := by
        have hlog := ((lim k).trans (lim' k hk)).trans hL'
        have h₁ := mul_le_mul hL' hlog (Real.log_nonneg (by linarith only [hTp]))
          (show 0≤(K+10:ℝ) by positivity)
        have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0≤3*C*(2:ℝ)^k by positivity)
        linarith only [h₂]
  calc
    _ ≤ ∑ k∈range (K+2), 6*C*(K+10:ℝ)^2 := by
      apply sum_le_sum
      intro k hk
      rw [sum_add_distrib,div_le_iff₀ (by positivity : 0<(2:ℝ)^k)]
      have h₁ := bk k hk plainCoe (fun y _ => by
        rw [plainCoe,Complex.norm_natCast,ord_cast_eq]
        linarith only [mulZ_nn y])
      have h₂ := bk k hk (logCoe ((2:ℝ)^k)) (fun y hy => by
        rw [←ord_cast_eq]
        exact coeff_dominates hy)
      linarith only [h₁,h₂]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_ofNat]
      have h := mul_le_mul_of_nonneg_right
        (show (K+2:ℝ)≤K+10 by linarith) (show 0≤6*C*(K+10:ℝ)^2 by positivity)
      linarith only [h]

end
end LogMoment

namespace LogMoment
open CutAvg Finset
noncomputable section

def truncSpec (rh : RiemannHypothesis) (j : ℕ) (x : ℝ) : ℂ :=
  spec x (positiveOrdinates rh ((2:ℝ)^(j+2)))

def spectrumEnergy (rh : RiemannHypothesis) (j i : ℕ) : ℝ :=
  ∑ x∈Ico (2*2^j:ℕ) (4*2^j), ‖truncSpec rh j x-truncSpec rh j (x-2^i:ℕ)‖^2

theorem trunc_parts (rh : RiemannHypothesis) {j J : ℕ} (h : j≤J) (x : ℝ) :
    truncSpec rh j x = ∑ k∈range (j+2),
      spec x (slab (positiveOrdinates rh ((2:ℝ)^(J+2))) k) := by
  unfold truncSpec
  rw [←slab_trunc _ _ (by omega)]
  congr 1
  ext y
  simp only [mem_filter,positiveOrdinates_spec,Set.mem_Ioc]
  have hp : (2:ℝ)^(j+2)≤2^(J+2) := pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · intro hy
    exact ⟨⟨⟨hy.1.1,hy.1.2.trans hp⟩,hy.2⟩,hy.1.2⟩
  · intro hy
    exact ⟨⟨hy.1.1.1,hy.2⟩,hy.1.2⟩

theorem spectrum_damp (rh : RiemannHypothesis) {i j K : ℕ} (hij : i≤j) (hK : j≤K) :
    spectrumEnergy rh j i / ((2:ℝ)^j*2^i) ≤
      4096*(∑ k∈range (j+2), (2/3:ℝ)^indexGap (i+k) j *
        logSlab (slab (positiveOrdinates rh ((2:ℝ)^(K+2))) k) ((2:ℝ)^j) ((2:ℝ)^k) / 2^k) := by
  let G := positiveOrdinates rh ((2:ℝ)^(K+2))
  let A := fun k : ℕ => slab G k
  let s := Ico (2*2^j:ℕ) (4*2^j)
  let J := range (j+2)
  let a := (2:ℝ)^j*2^i
  let z := fun (x k : ℕ) => spec x (A k)-spec (x-2^i:ℕ) (A k)
  have ha : 0<a := by dsimp [a]; positivity
  have h₁ (x : ℕ) : truncSpec rh j x-truncSpec rh j (x-2^i:ℕ) = ∑ k∈J, z x k := by
    rw [trunc_parts rh hK _,trunc_parts rh hK _,sum_sub_distrib]
  have he : spectrumEnergy rh j i ≤ 8*(∑ k∈J, slabEnergy (A k) (2^j) (2^i)/gWeight i k j) := by
    unfold spectrumEnergy
    change (∑ x∈s, ‖truncSpec rh j (x:ℝ)-truncSpec rh j (x-2^i:ℕ)‖^2)≤_
    simp_rw [h₁]
    calc
      _ ≤ ∑ x∈s, 8*(∑ k∈J, ‖z x k‖^2/gWeight i k j) :=
        sum_le_sum (fun x _ => weighted_dyadic_cauchy J (z x) i j)
      _ = _ := by
        rw [←mul_sum,sum_comm]
        congr 1
        exact sum_congr rfl (fun k _ => by rw [slabEnergy,sum_div])
  change spectrumEnergy rh j i/a ≤ 4096*(∑ k∈J, (2/3:ℝ)^indexGap (i+k) j *
    logSlab (A k) ((2:ℝ)^j) ((2:ℝ)^k) / 2^k)
  refine (div_le_div_of_nonneg_right he ha.le).trans ?_
  rw [mul_div_assoc,sum_div]
  calc
    _ ≤ 8*(∑ k∈J, 512*((2/3:ℝ)^indexGap (i+k) j*logSlab (A k) (2^j) (2^k)/2^k)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro k hk
      have h := slab_energy (A k) hij ((mem_range.mp hk).le.trans (by omega))
      exact (show slabEnergy (A k) (2^j) (2^i)/gWeight i k j/a =
        slabEnergy (A k) (2^j) (2^i)/(a*gWeight i k j) by ring).le.trans
        (h.trans_eq (by ring))
    _ = _ := by rw [←mul_sum];ring

theorem spectrum_j (rh : RiemannHypothesis) {j K : ℕ} (hK : j≤K)
    (I : Finset ℕ) (hI : ∀ i∈I, i≤j) :
    (∑ i∈I, spectrumEnergy rh j i/((2:ℝ)^j*2^i)) ≤
      24576*(∑ k∈range (K+2), logSlab
        (slab (positiveOrdinates rh ((2:ℝ)^(K+2))) k) ((2:ℝ)^j) ((2:ℝ)^k) / 2^k) := by
  let w := fun k => logSlab (slab (positiveOrdinates rh ((2:ℝ)^(K+2))) k) ((2:ℝ)^j) ((2:ℝ)^k) / 2^k
  have hw (k : ℕ) : 0≤w k := div_nonneg (logSlab_nonneg _ _ _) (by positivity)
  calc
    _ ≤ ∑ i∈I, 4096*(∑ k∈range (j+2), (2/3:ℝ)^indexGap (i+k) j * w k) := by
      apply sum_le_sum
      intro i hi
      refine (spectrum_damp rh (hI i hi) hK).trans_eq ?_
      apply congrArg (fun r : ℝ => 4096*r)
      exact sum_congr rfl (fun k _ => by dsimp [w];ring)
    _ = 4096*(∑ k∈range (j+2), (∑ i∈I, (2/3:ℝ)^indexGap (i+k) j)*w k) := by
      rw [←mul_sum,sum_comm]
      exact congrArg (fun r : ℝ => 4096*r) (sum_congr rfl (fun k _ => by rw [sum_mul]))
    _ ≤ 4096*(∑ k∈range (j+2), 6*w k) := mul_le_mul_of_nonneg_left
      (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (atten_sum I k j) (hw k))) (by norm_num)
    _ ≤ _ := by
      rw [←mul_sum,←mul_assoc]
      norm_num only [show (4096:ℝ)*6=24576 by norm_num]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (range_mono (show j+2≤K+2 by omega)) (fun k _ _ => hw k)) (by norm_num : (0:ℝ)≤24576)

theorem spectrum_global (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0<C ∧ ∀ K : ℕ, ∀ I : ℕ→Finset ℕ,
      (∀ j∈range K, ∀ i∈I j, i≤j) →
      (∑ j∈range K, ∑ i∈I j, spectrumEnergy rh j i/((2:ℝ)^j*2^i))≤C*(K+10:ℝ)^3 := by
  obtain ⟨C,hC,h⟩ := slab_log_total rh
  refine ⟨24576*C,by positivity,?_⟩
  intro K I hI
  let G := positiveOrdinates rh ((2:ℝ)^(K+2))
  let v := fun j k : ℕ => logSlab (slab G k) ((2:ℝ)^j) ((2:ℝ)^k)
  calc
    _ ≤ ∑ j∈range K, 24576*(∑ k∈range (K+2), v j k/2^k) :=
      sum_le_sum (fun j hj => spectrum_j rh (mem_range.mp hj).le (I j) (hI j hj))
    _ = 24576*(∑ k∈range (K+2), (∑ j∈range K, v j k)/2^k) := by
      rw [←mul_sum,sum_comm]
      exact congrArg (fun r : ℝ => 24576*r) (sum_congr rfl (fun k _ => by rw [sum_div]))
    _ ≤ _ := (mul_le_mul_of_nonneg_left (h K G (Subset.refl _)) (by norm_num)).trans_eq
      (by ring)

end
end LogMoment

namespace LogMoment
open CutAvg StepVariance Finset
noncomputable section

theorem medium_error (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0<C ∧ ∀ j : ℕ, ∀ I : Finset ℕ,
      (∀ i∈I, i≤j ∧ (Real.log ((2:ℝ)^(j+2)))^2≤(2:ℝ)^i) →
      (∑ i∈I, realEnergy (2^j) (2^i)/((2:ℝ)^j*2^i)) ≤
      8*(∑ i∈I, spectrumEnergy rh j i/((2:ℝ)^j*2^i)) + C*(Real.log ((2:ℝ)^(j+2)))^2 := by
  obtain ⟨A,hA,h⟩ := E_error rh
  refine ⟨64*A^2,by positivity,?_⟩
  intro j I hI
  let M : ℕ := 2^j
  let N : ℕ := 4*M
  let B : ℝ := budget N
  let U := Ico (2*M) (4*M)
  have hM : 0<M := by dsimp [M]; positivity
  have hN : 4≤N := by dsimp [N]; omega
  have hB : 0<B := zero_lt_one.trans_le (one_le_pow₀ (logN hN))
  have hn : (N:ℝ)=(2:ℝ)^(j+2) := by simp [N,M,pow_add];ring
  have hu (x : ℕ) (hx : 1≤x) (hxN : x≤N) :
      |E x+2*(truncSpec rh j x).re|≤A*B := by
    have h₁ := h N hN x hx hxN
    simpa only [truncSpec,hn] using h₁
  have he (i : ℕ) (hi : i∈I) : realEnergy M (2^i) ≤
      8*spectrumEnergy rh j i+32*A^2*B^2*M := by
    have hi' : (2:ℕ)^i≤M := Nat.pow_le_pow_right (by norm_num) (hI i hi).1
    have hp (x : ℕ) (hx : x∈U) :
        (D (2^i) x)^2 ≤ 8*‖truncSpec rh j x-truncSpec rh j (x-2^i:ℕ)‖^2+8*A^2*B^2 := by
      have hx₁ := mem_Ico.mp hx
      have e₁ := hu x (by omega) (by omega)
      have e₂ := hu (x-2^i) (by omega) ((Nat.sub_le _ _).trans (by omega))
      let z := truncSpec rh j x-truncSpec rh j (x-2^i:ℕ)
      let e := (E x+2*(truncSpec rh j x).re)-(E (x-2^i)+2*(truncSpec rh j (x-2^i:ℕ)).re)
      have he₀ : D (2^i) x=e-2*z.re := by dsimp [D,e,z]; ring
      have he₁ : |e|≤2*(A*B) := by
        exact (abs_sub _ _).trans (by linarith only [e₁,e₂])
      have he₂ := pow_le_pow_left₀ (abs_nonneg _) he₁ 2
      rw [sq_abs] at he₂
      have hz := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2
      rw [sq_abs] at hz
      rw [he₀]
      change (e-2*z.re)^2 ≤ 8*‖z‖^2+8*A^2*B^2
      nlinarith only [he₂,hz,sq_nonneg (e+2*z.re)]
    have hcard : (U.card:ℝ)≤4*(M:ℝ) := by
      rw [show U=Ico (2*M) (4*M) by rfl,Nat.card_Ico]
      exact_mod_cast Nat.sub_le (4*M) (2*M)
    calc
      _ ≤ ∑ x∈U, (8*‖truncSpec rh j x-truncSpec rh j (x-2^i:ℕ)‖^2+8*A^2*B^2) :=
        sum_le_sum hp
      _ = 8*spectrumEnergy rh j i+(U.card:ℝ)*(8*A^2*B^2) := by
        rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,spectrumEnergy]
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_right hcard (show 0≤8*A^2*B^2 by positivity)
        linarith only [h₁]
  have hB' (i : ℕ) (hi : i∈I) : B≤(2:ℝ)^i := by unfold B budget;rw [hn]; exact (hI i hi).2
  have hmcast : (M:ℝ)=(2:ℝ)^j := by simp [M]
  rw [←hmcast]
  change (∑ i∈I, realEnergy M (2^i)/((M:ℝ)*2^i)) ≤ _
  have h₁ (i : ℕ) (hi : i∈I) :
      realEnergy M (2^i)/((M:ℝ)*2^i) ≤ 8*(spectrumEnergy rh j i/((M:ℝ)*2^i))+
        (32*A^2*B^2)*(1/(2:ℝ)^i) := by
    apply (div_le_div_of_nonneg_right (he i hi) (by positivity)).trans_eq
    field_simp
  calc
    _ ≤ ∑ i∈I, (8*(spectrumEnergy rh j i/((M:ℝ)*2^i))+(32*A^2*B^2)*(1/(2:ℝ)^i)) := sum_le_sum h₁
    _ = 8*(∑ i∈I, spectrumEnergy rh j i/((M:ℝ)*2^i))+
        (32*A^2*B^2)*(∑ i∈I, 1/(2:ℝ)^i) := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
    _ ≤ _ := by
      have hT := mul_le_mul_of_nonneg_left (tail_dyadic hB hB')
        (show 0≤32*A^2*B^2 by positivity)
      have hE : 32*A^2*B^2*(2/B)=64*A^2*B := by field_simp; ring
      rw [hE] at hT
      have hBN : B = (Real.log ((2:ℝ)^(j+2)))^2 := by unfold B budget; rw [hn]
      rw [hBN] at hT ⊢
      exact add_le_add_right hT _

theorem real_energy_all (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0<C ∧ ∀ K : ℕ, ∀ I : Finset ℕ,
      (∑ j∈range K, ∑ i∈I, realEnergy (2^j) (2^i)/((2:ℝ)^j*2^i))≤C*(K+10:ℝ)^3 := by
  obtain ⟨B,hB,hShort⟩ := real_energy_short
  obtain ⟨C,hC,hLarge⟩ := real_energy_large rh
  obtain ⟨A,hA,hMedium⟩ := medium_error rh
  obtain ⟨R,hR,hSpectral⟩ := spectrum_global rh
  refine ⟨8*R+A+B+C,by positivity,?_⟩
  intro K I
  let S := fun j => I.filter (fun i => i≤j ∧ (2:ℝ)^i≤(Real.log ((2:ℝ)^(j+2)))^2)
  let L := fun j => I.filter (fun i => ¬i≤j)
  let M := fun j => I.filter (fun i => i≤j ∧ ¬((2:ℝ)^i≤(Real.log ((2:ℝ)^(j+2)))^2))
  let f := fun j i => realEnergy (2^j) (2^i)/((2:ℝ)^j*2^i)
  let g := fun j => (Real.log ((2:ℝ)^(j+2)))^2
  have hsplit (j : ℕ) : (∑ i∈I, f j i) = (∑ i∈S j, f j i)+(∑ i∈L j, f j i)+∑ i∈M j, f j i := by
    rw [←sum_filter_add_sum_filter_not (p:=fun i : ℕ => i≤j)]
    have h := sum_filter_add_sum_filter_not (s:=I.filter fun i => i≤j)
      (f:=f j) (p:=fun i => (2:ℝ)^i≤g j)
    rw [filter_filter,filter_filter] at h
    dsimp [S,L,M,g] at *
    linarith only [h]
  have h₁ (j : ℕ) : (∑ i∈S j, f j i)≤B*g j := by
    have hh : (4:ℝ)*((2^j:ℕ):ℝ)=(2:ℝ)^(j+2) := by
      rw [Nat.cast_pow,Nat.cast_ofNat,pow_add]
      norm_num
      ring
    have he : (Real.log (4*((2^j:ℕ):ℝ)))^2=g j :=
      congrArg (fun t : ℝ => (Real.log t)^2) hh
    have hs := hShort (M:=2^j) (by positivity) (S j) (fun i hi => by
      have u := (mem_filter.mp hi).2
      refine ⟨Nat.pow_le_pow_right (by norm_num) u.1,?_⟩
      rw [he]
      exact u.2)
    rw [he] at hs
    simpa only [f,Nat.cast_pow,Nat.cast_ofNat] using hs
  have h₂ (j : ℕ) : (∑ i∈L j, f j i)≤C := by
    have hs := hLarge (M:=2^j) (by positivity) (L j) (fun i hi => by
      have hi' := (mem_filter.mp hi).2
      have hu : (2:ℝ)^j≤2^i := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using hu)
    simpa only [f,Nat.cast_pow,Nat.cast_ofNat] using hs
  have h₃ (j : ℕ) : (∑ i∈M j, f j i) ≤
      8*(∑ i∈M j, spectrumEnergy rh j i/((2:ℝ)^j*2^i))+A*g j :=
    hMedium j _ (fun i hi => ⟨(mem_filter.mp hi).2.1,(le_of_not_ge (mem_filter.mp hi).2.2)⟩)
  have hg (j : ℕ) (hj : j∈range K) : g j≤(K+10:ℝ)^2 := by
    unfold g
    rw [Real.log_pow]
    apply pow_le_pow_left₀ (by positivity)
    have h := mul_le_mul_of_nonneg_left
      (by linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)] : Real.log 2≤1)
      (Nat.cast_nonneg (α:=ℝ) (j+2))
    have hj' : (j:ℝ)≤K := by exact_mod_cast (mem_range.mp hj).le
    push_cast at h ⊢
    linarith only [h,hj']
  have hTot : (∑ j∈range K, g j)≤(K+10:ℝ)^3 := by
    refine (sum_le_sum hg).trans ?_
    rw [sum_const,nsmul_eq_mul,card_range]
    have h := mul_le_mul_of_nonneg_right (show (K:ℝ)≤K+10 by linarith) (sq_nonneg (K+10:ℝ))
    linarith only [h]
  have hK : (K:ℝ) ≤ (K+10:ℝ)^3 := by
    have h := le_self_pow₀ (show 1≤(K:ℝ)+10 by linarith [Nat.cast_nonneg (α:=ℝ) K])
      (show 3≠0 by decide)
    linarith only [h]
  change (∑ j∈range K, ∑ i∈I, f j i)≤_
  rw [sum_congr rfl (fun j _ => hsplit j)]
  calc
    _ ≤ ∑ j∈range K, (B*g j+C+(8*(∑ i∈M j, spectrumEnergy rh j i/((2:ℝ)^j*2^i))+A*g j)) :=
      sum_le_sum (fun j _ => by linarith only [h₁ j,h₂ j,h₃ j])
    _ = (A+B)*(∑ j∈range K, g j)+C*K+8*(∑ j∈range K,
      ∑ i∈M j, spectrumEnergy rh j i/((2:ℝ)^j*2^i)) := by
        rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,
          sum_const,nsmul_eq_mul,card_range]
        ring
    _ ≤ _ := by
      have hSpec := hSpectral K M (fun j _ i hi => (mem_filter.mp hi).2.1)
      have h₁ := mul_le_mul_of_nonneg_left hTot (show 0≤A+B by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hK hC.le
      linarith only [h₁,h₂,hSpec]

end
end LogMoment
