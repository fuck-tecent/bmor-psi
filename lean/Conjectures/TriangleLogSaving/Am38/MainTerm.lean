import Conjectures.TriangleLogSaving.Am38.Kernel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace GramSum
open Complex Finset MeasureTheory ArithmeticFunction Filter
open scoped Topology

variable {y T : ℝ}

def sig : ℝ := 5/4

def beta (y T : ℝ) (n : ℕ) := (2*Real.pi*y*n)/T

def heightScale (y T : ℝ) := T/(2*Real.pi*y)

def coeff (n : ℕ) : ℝ := vonMangoldt n/(n:ℝ)^sig

def waveProd (t : ℝ) (n : ℕ) : ℂ := osc (-t*Real.log n)

def rawTerm (y T : ℝ) (n : ℕ) (t : ℝ) :=
  model sig y t*waveProd t n*(w (t/T):ℂ)

def formalS (y T : ℝ) (n : ℕ) :=
  osc (-(T*beta y T n)-Real.pi/4)*stationary (beta y T n) T

lemma osc_add (x y : ℝ) : osc (x+y) = osc x*osc y := by
  rw [osc,osc,osc,← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma coeff_nn (n : ℕ) : 0 ≤ coeff n := by
  unfold coeff
  exact div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (by positivity) _)

lemma coeff_zero : coeff 0 = 0 := by simp [coeff]

lemma term_eq (n : ℕ) (t : ℝ) :
    LSeries.term (fun n => ↑(vonMangoldt n)) (pt sig t) n =
      (coeff n:ℂ)*waveProd t n := by
  rcases n.eq_zero_or_pos with h|h
  · simp [h,LSeries.term,coeff_zero]
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have hr : 0 < (n:ℝ) := by exact_mod_cast h
  have ha : (n:ℂ)^(pt sig t)*waveProd t n = ↑((n:ℝ)^sig) := by
    rw [cpow_def_of_ne_zero hn,show log (n:ℂ) = (Real.log n:ℂ) by
        rw [ofReal_log hr.le,ofReal_natCast],waveProd,osc,← exp_add,
      show (Real.log n:ℂ)*pt sig t+((-t*Real.log n:ℝ):ℂ)*I = (Real.log n*sig:ℝ) by
        unfold pt; push_cast; ring,
      ← ofReal_exp,← Real.rpow_def_of_pos hr]
  rw [LSeries.term_def₀ (by simp),cpow_neg,coeff,ofReal_div]
  have hb : (n:ℂ)^(pt sig t) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn)
  have hc : (((n:ℝ)^sig:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne'
  field_simp
  linear_combination -↑(vonMangoldt n)*ha

lemma coeff_sum : Summable coeff := by
  have h := LSeriesSummable_vonMangoldt (s:=pt sig 0) (by rw [pt_re,sig]; norm_num)
  change Summable (LSeries.term (fun n => ↑(vonMangoldt n)) (pt sig 0)) at h
  simpa only [term_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coeff_nn _),
    waveProd,osc_norm,mul_one] using h.norm

lemma neg_logDeriv_eq (t : ℝ) :
    -logDeriv riemannZeta (pt sig t) = ∑' n : ℕ, (coeff n:ℂ)*waveProd t n := by
  change -(deriv riemannZeta (pt sig t)/riemannZeta (pt sig t)) = _
  rw [← neg_div,← LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by rw [pt_re,sig]; norm_num)]
  exact tsum_congr fun n => term_eq n t

lemma beta_pos (hy : 0 < y) (hT : 0 < T) {n : ℕ} (hn : 0 < n) : 0 < beta y T n := by
  unfold beta
  positivity

lemma scale_beta (hy : 0 < y) (hT : 0 < T) (n : ℕ) : beta y T n*heightScale y T = n := by
  unfold beta heightScale
  field_simp

lemma raw_eq {y T u : ℝ} (hy : 0 < y) (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (hu : u ∈ Set.Icc (1:ℝ) 2) :
    rawTerm y T n (T*u) =
      (((heightScale y T)^(3/4:ℝ):ℝ):ℂ)*osc (-(T*beta y T n)-Real.pi/4)*
        intg amp (beta y T n) T u := by
  have hp : 0 < u := zero_lt_one.trans_le hu.1
  have hb := beta_pos hy hT hn
  have hU : 0 < heightScale y T := by unfold heightScale; positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : T*u/(2*Real.pi*y)=heightScale y T*u := by unfold heightScale; ring
  have he2 : (heightScale y T*u)/(n:ℝ)=u/beta y T n := by
    apply (div_eq_div_iff hn'.ne' hb.ne').mpr
    nlinarith [scale_beta hy hT n]
  have hphase : modelArg y (T*u)+(-(T*u)*Real.log n) =
      -(T*beta y T n)-Real.pi/4+(T*phase (beta y T n) u) := by
    unfold modelArg phase
    have hlog : Real.log (heightScale y T*u)-Real.log n = Real.log (u/beta y T n) := by
      rw [← Real.log_div (mul_pos hU hp).ne' hn'.ne',he2]
    rw [he]
    linear_combination T*u*hlog
  rw [rawTerm,model,waveProd,mul_assoc (modelAmp sig y (T*u):ℂ) (osc (modelArg y (T*u))) _,
    ← osc_add,intg,wav,amp_eq hu,A,modelAmp]
  rw [he,sig,show (5/4:ℝ)-1/2=3/4 by norm_num,Real.mul_rpow hU.le hp.le,
    hphase,osc_add,mul_div_cancel_left₀ _ hT.ne']
  push_cast
  ring

lemma raw_norm (y T t : ℝ) (n : ℕ) (hy : 0 < y) (ht : 0 < t) :
    ‖rawTerm y T n t‖ ≤ modelAmp sig y t := by
  rw [rawTerm,norm_mul,norm_mul,model_norm hy ht,waveProd,osc_norm,mul_one,
    norm_real,Real.norm_eq_abs,abs_of_nonneg (w_bound _).1]
  exact mul_le_of_le_one_right (by unfold modelAmp; positivity) (w_bound _).2

lemma raw_int {y T : ℝ} (hy : 0 < y) (hT : 0 < T) {n : ℕ} (hn : 0 < n) :
    (∫ t in T..2*T, rawTerm y T n t) =
      T*(((heightScale y T)^(3/4:ℝ):ℝ):ℂ)*formalS y T n := by
  have h := intervalIntegral.integral_comp_mul_left (rawTerm y T n) hT.ne' (a:=1) (b:=2)
  rw [mul_one,mul_comm T 2,Complex.real_smul,Complex.ofReal_inv] at h
  rw [intervalIntegral.integral_congr (g:=fun u => (((heightScale y T)^(3/4:ℝ):ℝ):ℂ)*
        osc (-(T*beta y T n)-Real.pi/4)*intg amp (beta y T n) T u)
        (fun u hu => raw_eq hy hT hn (by simpa only [Set.uIcc_of_le (by norm_num : (1:ℝ)≤2)] using hu)),
    intervalIntegral.integral_const_mul] at h
  have hT' : (T:ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
  unfold formalS stationary
  have hh := congrArg (fun z : ℂ => (T:ℂ)*z) h
  simp only [← mul_assoc,mul_inv_cancel₀ hT',one_mul] at hh
  rw [← hh]
  ring

end GramSum
end

noncomputable section
namespace GramSum
open Complex Finset ArithmeticFunction Filter

variable {y T : ℝ}

def oscCarry (y T : ℝ) (n : ℕ) := osc (-(T*beta y T n)-Real.pi/4)

def lead (y T : ℝ) (n : ℕ) :=
  oscCarry y T n * (amp (beta y T n):ℂ)*fmain (beta y T n)/(scale T:ℂ)

def factor (y T : ℝ) := (heightScale y T)^(3/4:ℝ)/(2*Real.pi)

def winN (y T : ℝ) (n : ℕ) :=
  if n ≤ ⌊2*heightScale y T⌋₊ then w (max 1 (n/heightScale y T)) else 0

lemma height_pos (hy : 0 < y) (hT : 0 < T) : 0 < heightScale y T := by unfold heightScale; positivity

lemma beta_div (hy : 0 < y) (hT : 0 < T) (n : ℕ) :
    beta y T n = (n:ℝ)/heightScale y T :=
  (eq_div_iff (height_pos hy hT).ne').mpr (scale_beta hy hT n)

lemma amp_beta (hy : 0 < y) (hT : 0 < T) (n : ℕ) :
    amp (beta y T n) = (beta y T n)^(3/4:ℝ)*winN y T n := by
  unfold winN
  have hU := height_pos hy hT
  by_cases hn : (n:ℝ) ≤ 2*heightScale y T
  · rw [ite_eq_left (Nat.le_floor hn),← beta_div hy hT]
    have he : beta y T n ≤ 2 := by rw [beta_div hy hT]; exact (div_le_iff₀ hU).mpr hn
    rcases le_or_gt (1:ℝ) (beta y T n) with h|h
    · rw [amp_eq ⟨h,he⟩,A,max_eq_right h]
    · rw [max_eq_left h.le,w_one,mul_zero]
      exact amp_support (fun hh => h.not_ge hh.1.le)
  · have hn' : ¬ n ≤ ⌊2*heightScale y T⌋₊ := by
      intro h
      exact hn ((Nat.le_floor_iff (by positivity : 0 ≤ 2*heightScale y T)).mp h)
    rw [ite_eq_right hn',mul_zero]
    have he : 2 < beta y T n := by
      rw [beta_div hy hT]
      exact (lt_div_iff₀ hU).mpr (lt_of_not_ge hn)
    exact amp_support (fun h => he.not_ge h.2.le)

lemma amp_algebra (hy : 0 < y) (hT : 0 < T) {n : ℕ} (hn : 0 < n) :
    factor y T * ((n:ℝ)^(sig))⁻¹ * (beta y T n)^(3/4:ℝ) *
      Real.sqrt (2*Real.pi*beta y T n)/scale T =
    Real.sqrt y/T := by
  have hp := height_pos hy hT
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb := beta_pos hy hT hn
  have h2π : 0 < 2*Real.pi := by positivity
  unfold factor
  rw [show (heightScale y T)^(3/4:ℝ)/(2*Real.pi)*((n:ℝ)^sig)⁻¹*(beta y T n)^(3/4:ℝ) =
    ((heightScale y T)^(3/4:ℝ)*(beta y T n)^(3/4:ℝ))*((n:ℝ)^sig)⁻¹/(2*Real.pi) by ring,
    ← Real.mul_rpow hp.le hb.le,mul_comm (heightScale y T),scale_beta hy hT,
    ← Real.rpow_neg hn'.le,← Real.rpow_add hn',
    show (3/4:ℝ)+(-sig)= -(1/2:ℝ) by norm_num [sig],Real.rpow_neg hn'.le,← Real.sqrt_eq_rpow]
  rw [show 2*Real.pi*beta y T n = ((2*Real.pi)^2*y*n)/T by unfold beta; ring,
    Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
    Real.sqrt_sq h2π.le]
  have hsn := Real.sqrt_pos.mpr hn'
  have hst := scale_pos hT
  change ((n:ℝ).sqrt)⁻¹/(2*Real.pi)*((2*Real.pi*Real.sqrt y*Real.sqrt n)/scale T)/scale T = _
  field_simp [h2π.ne', hsn.ne',hst.ne']
  rw [scale_sq hT.le]

lemma osc_beta (hy : 0 < y) (hT : 0 < T) {n : ℕ} (hn : 0 < n) :
    oscCarry y T n*fmain (beta y T n) =
      (Real.sqrt (2*Real.pi*beta y T n):ℂ)*osc (-2*Real.pi*y*n) := by
  rw [oscCarry,fmain_eq (beta_pos hy hT hn)]
  rw [show osc (-(T*beta y T n)-Real.pi/4)*(↑(Real.sqrt (2*Real.pi*beta y T n))*osc (Real.pi/4)) =
    ↑(Real.sqrt (2*Real.pi*beta y T n))*(osc (-(T*beta y T n)-Real.pi/4)*osc (Real.pi/4)) by ring,
    ← osc_add,sub_add_cancel]
  congr 2
  unfold beta
  field_simp

lemma lead_eq (hy : 0 < y) (hT : 0 < T) (n : ℕ) :
    (factor y T:ℂ)*(coeff n:ℂ)*lead y T n =
      ((Real.sqrt y/T:ℝ):ℂ)*(vonMangoldt n*winN y T n:ℝ)*osc (-2*Real.pi*y*n) := by
  rcases n.eq_zero_or_pos with h|h
  · simp [h,coeff_zero]
  rw [lead,show oscCarry y T n*↑(amp (beta y T n))*fmain (beta y T n) =
    ↑(amp (beta y T n))*(oscCarry y T n*fmain (beta y T n)) by ring,
    osc_beta hy hT h,amp_beta hy hT,coeff]
  push_cast
  have he := congrArg (fun z : ℝ => (z:ℂ)) (amp_algebra (y:=y) hy hT h)
  push_cast at he
  linear_combination ((vonMangoldt n:ℂ)*(winN y T n:ℂ)*osc (-2*Real.pi*y*n)) * he

end GramSum
end

noncomputable section
namespace GramSum
open Complex Finset MeasureTheory Filter ArithmeticFunction
open scoped Topology Classical

variable {y T E U : ℝ}

def midN (y T : ℝ) :=
  (Icc 1 ⌊4*heightScale y T⌋₊).filter fun n => (1/2:ℝ) ≤ beta y T n

lemma mem_mid {n : ℕ} (hy : 0 < y) (hT : 0 < T) :
    n ∈ midN y T ↔ beta y T n ∈ Set.Icc (1/2:ℝ) 4 := by
  have hU := height_pos hy hT
  have h4 : 0 ≤ 4*heightScale y T := by positivity
  rw [midN,mem_filter,mem_Icc,Set.mem_Icc,Nat.le_floor_iff h4]
  rw [and_comm]
  have he : beta y T n ≤ 4 ↔ (n:ℝ) ≤ 4*heightScale y T := by
    rw [beta_div hy hT,div_le_iff₀ hU]
  rw [he]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · intro h
    refine ⟨h.1,?_,h.2⟩
    by_contra! hn
    have hn' : n = 0 := by omega
    norm_num [hn',beta] at h

lemma coeff_mid (hy : 0 < y) (hT : 0 < T) :
    ∑ n ∈ midN y T, coeff n ≤
      ((Real.log 4+4)*(4*heightScale y T))/((heightScale y T/2)^sig) := by
  have hU := height_pos hy hT
  have hsub : midN y T ⊆ Ioc 0 ⌊4*heightScale y T⌋₊ := by
    intro n hn
    obtain ⟨hN,_⟩ := mem_filter.mp hn
    obtain ⟨ha,hb⟩ := mem_Icc.mp hN
    exact mem_Ioc.mpr ⟨by omega,hb⟩
  calc
    _ ≤ ∑ n ∈ midN y T, vonMangoldt n/((heightScale y T/2)^sig) := by
      apply sum_le_sum
      intro n hn
      have hh := ((mem_mid hy hT).mp hn).1
      rw [beta_div hy hT,le_div_iff₀ hU] at hh
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by unfold sig; positivity)
        (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num [sig]))
    _ ≤ _ := by
      rw [← sum_div]
      apply div_le_div_of_nonneg_right _ (by unfold sig; positivity)
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => vonMangoldt_nonneg)).trans
        (Chebyshev.psi_le_const_mul_self (by positivity))

lemma formalS_bd (y T : ℝ) (n : ℕ) : ‖formalS y T n‖ ≤ 2 := by
  rw [formalS,norm_mul,osc_norm,one_mul,stationary]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=1) (b:=2)
    (C:=2) (f:=intg amp (beta y T n) T) (fun x _ => by
      rw [intg,norm_mul,wav,osc_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact amp_bd x)
  exact h.trans (by norm_num)

lemma formal_sum (y T : ℝ) : Summable (fun n : ℕ => (coeff n:ℂ)*formalS y T n) := by
  refine Summable.of_norm_bounded (Summable.mul_right 2 coeff_sum) fun n => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coeff_nn n)]
  exact mul_le_mul_of_nonneg_left (formalS_bd y T n) (coeff_nn n)

lemma lead_zero (hy : 0 < y) (hT : 0 < T) {n : ℕ} (hn : n ∉ Icc 0 ⌊2*heightScale y T⌋₊) :
    lead y T n = 0 := by
  have hU := height_pos hy hT
  have he : ¬ n ≤ ⌊2*heightScale y T⌋₊ := fun h => hn (mem_Icc.mpr ⟨Nat.zero_le _,h⟩)
  rw [lead,amp_beta hy hT,winN,ite_eq_right he,mul_zero,ofReal_zero,mul_zero,zero_mul,zero_div]

lemma lead_sum (hy : 0 < y) (hT : 0 < T) :
    HasSum (fun n : ℕ => (coeff n:ℂ)*lead y T n)
      (∑ n ∈ Icc 0 ⌊2*heightScale y T⌋₊, (coeff n:ℂ)*lead y T n) := by
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [lead_zero hy hT hn,mul_zero]

def modelSum (y T : ℝ) := (factor y T:ℂ)*(∑' n : ℕ, (coeff n:ℂ)*formalS y T n)

def leadSum (y T : ℝ) :=
  (factor y T:ℂ)*(∑ n ∈ Icc 0 ⌊2*heightScale y T⌋₊, (coeff n:ℂ)*lead y T n)

def Ccoeff := ∑' n : ℕ, coeff n

lemma Ccoeff_nn : 0 ≤ Ccoeff := tsum_nonneg coeff_nn

lemma model_err_sum (hy : 0 < y) (hT : 0 < T) (hE : 0 ≤ E)
    (hs : ∀ b ∈ Set.Icc (1/2:ℝ) 4,
      ‖(scale T:ℂ)*stationary b T-(amp b:ℂ)*fmain b‖ ≤ E) :
    ‖modelSum y T-leadSum y T‖ ≤ factor y T *
      ((outsideC/T)*Ccoeff + (E/scale T)*((Real.log 4+4)*(4*heightScale y T))/((heightScale y T/2)^sig)) := by
  have hp := scale_pos hT
  have hU := height_pos hy hT
  have hf : 0 ≤ factor y T := by unfold factor; positivity
  let s := midN y T
  let f (n : ℕ) : ℝ := if n ∈ s then (E/scale T)*coeff n else 0
  have hsum : HasSum f (∑ n ∈ s, (E/scale T)*coeff n) := by
    rw [← show (∑ n ∈ s, f n) = ∑ n ∈ s, (E/scale T)*coeff n from
      sum_congr rfl (fun n hn => ite_eq_left hn)]
    exact hasSum_sum_of_ne_finset_zero (fun n hn => ite_eq_right hn)
  have hh (n : ℕ) : ‖(coeff n:ℂ)*formalS y T n-(coeff n:ℂ)*lead y T n‖ ≤
      ((outsideC/T)*coeff n)+f n := by
    rw [← mul_sub,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (coeff_nn n)]
    by_cases hn : n ∈ s
    · have hb := (mem_mid hy hT).mp hn
      have hp' : (scale T:ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
      rw [show f n = (E/scale T)*coeff n by simp [f,hn]]
      have he : formalS y T n-lead y T n = oscCarry y T n *
          (((scale T:ℂ)*stationary (beta y T n) T -
            (amp (beta y T n):ℂ)*fmain (beta y T n))/(scale T:ℂ)) := by
        unfold formalS lead oscCarry; field_simp
      rw [he,norm_mul,oscCarry,osc_norm,one_mul,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hp]
      have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hs _ hb) hp.le) (coeff_nn n)
      linarith [mul_nonneg (by
        unfold outsideC
        exact div_nonneg (div_nonneg (by have := ampD_pos; linarith) (Real.log_pos (by norm_num)).le) hT.le : 0 ≤ outsideC/T) (coeff_nn n)]
    · have hb : beta y T n ∉ Set.Icc (1/2:ℝ) 4 := fun h => hn ((mem_mid hy hT).mpr h)
      rcases n.eq_zero_or_pos with h|h
      · simp [h,coeff_zero,f]
      have ha : amp (beta y T n) = 0 := amp_support (fun he =>
        hb ⟨by linarith [he.1],by linarith [he.2]⟩)
      simp only [lead,ha,ofReal_zero,mul_zero,zero_mul,zero_div,sub_zero,f,ite_eq_right hn,add_zero]
      rw [formalS,norm_mul,osc_norm,one_mul,mul_comm (outsideC/T)]
      exact mul_le_mul_of_nonneg_left (outside_bd (beta_pos hy hT h) hT hb) (coeff_nn n)
  have he := ((formal_sum y T).hasSum.sub (lead_sum hy hT)).norm_le_of_bounded
    ((coeff_sum.hasSum.mul_left (outsideC/T)).add hsum) hh
  rw [modelSum,leadSum,← mul_sub,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hf]
  apply mul_le_mul_of_nonneg_left _ hf
  refine he.trans ?_
  rw [← mul_sum]
  have hu := mul_le_mul_of_nonneg_left (coeff_mid hy hT) (by positivity : 0 ≤ E/scale T)
  unfold s
  apply add_le_add le_rfl
  exact hu.trans (le_of_eq (by ring))

end GramSum
end

noncomputable section
namespace GramSum
open Complex Finset Filter ArithmeticFunction
open scoped Topology

variable {y T : ℝ}

def denom (y : ℝ) := 2*Real.pi*y
lemma denom_pos (hy : 0 < y) : 0 < denom y := by unfold denom; positivity

lemma height_lim (hy : 0 < y) : Tendsto (heightScale y) atTop atTop :=
  tendsto_id.atTop_div_const (denom_pos hy)

lemma lead_arith {a q : ℕ} (hy : 0 < (a:ℝ)/q) (hT : 0 < T) :
    leadSum ((a:ℝ)/q) T =
      ((1/(2*Real.pi*Real.sqrt ((a:ℝ)/q)):ℝ):ℂ) *
        twisted a q (heightScale ((a:ℝ)/q) T) := by
  let y := (a:ℝ)/q
  change leadSum y T = ((1/(2*Real.pi*Real.sqrt y):ℝ):ℂ)*twisted a q (heightScale y T)
  rw [leadSum,mul_sum,twisted]
  conv_rhs => rhs; rw [div_eq_mul_inv,sum_mul]
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [← mul_assoc,lead_eq hy hT,winN,ite_eq_left (mem_Icc.mp hn).2]
  have ho : osc (-2*Real.pi*y*n) = chirp a q n := by
    unfold osc chirp y
    rw [mul_comm I]
  rw [ho]
  have he : ((1/(2*Real.pi*Real.sqrt y):ℝ):ℂ)/(heightScale y T:ℂ) =
      ((Real.sqrt y/T:ℝ):ℂ) := by
    rw [← ofReal_div]
    congr 1
    have hS : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    have hyr : y/Real.sqrt y = Real.sqrt y :=
      (div_eq_iff hS.ne').mpr (Real.mul_self_sqrt hy.le).symm
    calc
      _ = (y/Real.sqrt y)/T := by unfold heightScale; field_simp [hT.ne',hS.ne',hy.ne',Real.pi_ne_zero]
      _ = _ := by rw [hyr]
  push_cast at he ⊢
  rw [← he,div_eq_mul_inv]
  dsimp only [y]
  ring

def mainLimit (a q : ℕ) : ℂ :=
  (3*(moebius q:ℂ))/(16*(Real.pi:ℂ)*Real.sqrt ((a:ℝ)/q)*(q.totient:ℂ))

lemma lead_lim {a q : ℕ} (hy : 0 < (a:ℝ)/q) (ha : a.Coprime q) :
    Tendsto (leadSum ((a:ℝ)/q)) atTop (𝓝 (mainLimit a q)) := by
  have : NeZero q := ⟨fun h => by simp [h] at hy⟩
  have hl := ((twisted_limit ha).comp (height_lim hy)).const_mul
    ((1/(2*Real.pi*Real.sqrt ((a:ℝ)/q)):ℝ):ℂ)
  have e : ((1/(2*Real.pi*Real.sqrt ((a:ℝ)/q)):ℝ):ℂ) *
       ((moebius q:ℂ)*(3/(8*(q.totient:ℂ)))) = mainLimit a q := by
    push_cast
    unfold mainLimit
    ring
  rw [e] at hl
  exact hl.congr' ((eventually_gt_atTop (0:ℝ)).mono fun T hT => (lead_arith hy hT).symm)

def tailC (y : ℝ) := (denom y) ^ (-(3/4):ℝ)*(outsideC*Ccoeff)/(2*Real.pi)

lemma tail_algebra (hy : 0 < y) (hT : 0 < T) :
     factor y T * ((outsideC/T)*Ccoeff) = tailC y * T ^ (-(1/4):ℝ) := by
  unfold factor tailC heightScale
  change ((T/denom y)^(3/4:ℝ)/(2*Real.pi))*((outsideC/T)*Ccoeff) = _
  rw [Real.div_rpow hT.le (denom_pos hy).le,Real.rpow_neg (denom_pos hy).le]
  have hp : T^(3/4:ℝ)/T = T^(-(1/4):ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one T]
    rw [← Real.rpow_sub hT]
    norm_num
  rw [← hp]
  ring

def midC (y : ℝ) := ((Real.log 4+4)*4*(2:ℝ)^sig)/(2*Real.pi*Real.sqrt (denom y))

lemma midC_pos (hy : 0 < y) : 0 < midC y := by
  unfold midC
  positivity [Real.log_pos (show (1:ℝ) < 4 by norm_num),denom_pos hy]

lemma mid_algebra (hy : 0 < y) (hT : 0 < T) (E : ℝ) :
    factor y T*((E/scale T)*((Real.log 4+4)*(4*heightScale y T)))/((heightScale y T/2)^sig) =
      midC y*E := by
  let U := heightScale y T
  have hU : 0 < U := height_pos hy hT
  have hp := denom_pos hy
  unfold factor midC scale
  change (U^(3/4:ℝ)/(2*Real.pi))*((E/T.sqrt)*((Real.log 4+4)*(4*U)))/((U/2)^sig) = _
  have hpow : U^(3/4:ℝ)*U/(U^sig)=Real.sqrt U := by
    conv_lhs => lhs; rhs; rw [← Real.rpow_one U]
    rw [← Real.rpow_add hU,← Real.rpow_sub hU,Real.sqrt_eq_rpow]
    norm_num [sig]
  rw [Real.div_rpow hU.le (by norm_num),div_div_eq_mul_div]
  have hsq : Real.sqrt U / Real.sqrt T = (Real.sqrt (denom y))⁻¹ := by
    change (T/denom y).sqrt / T.sqrt = _
    rw [Real.sqrt_div hT.le]
    field_simp [(Real.sqrt_pos.mpr hT).ne', (Real.sqrt_pos.mpr hp).ne']
  calc
    _ = ((Real.log 4+4)*4*(2:ℝ)^sig)/(2*Real.pi) *
        (U^(3/4:ℝ)*U/(U^sig)/Real.sqrt T)*E := by ring
    _ = _ := by rw [hpow,hsq]; ring

lemma model_diff_lim (hy : 0 < y) :
    Tendsto (fun T : ℝ => modelSum y T-leadSum y T) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let E := ε/(4*midC y)
  have hmc := midC_pos hy
  have hE : 0 < E := by unfold E; positivity
  obtain ⟨B,hB,hs⟩ := stationary_uniform E hE
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).const_mul (tailC y)
  rw [mul_zero,Metric.tendsto_nhds] at ht
  filter_upwards [eventually_ge_atTop B,ht _ (half_pos hε)] with T hT htail
  have hTp : 0 < T := by linarith
  rw [dist_zero_right,Real.norm_eq_abs] at htail
  rw [dist_zero_right]
  have hh := model_err_sum hy hTp hE.le (hs T hT)
  rw [mul_add,tail_algebra hy hTp,
    ← mul_div_assoc (factor y T),mid_algebra hy hTp] at hh
  have hq : midC y*E=ε/4 := by unfold E; field_simp [hmc.ne']
  rw [hq] at hh
  linarith [le_abs_self (tailC y*T^(-(1/4):ℝ))]

lemma model_lim {a q : ℕ} (hy : 0 < (a:ℝ)/q) (ha : a.Coprime q) :
    Tendsto (modelSum ((a:ℝ)/q)) atTop (𝓝 (mainLimit a q)) := by
  have hh := (model_diff_lim hy).add (lead_lim hy ha)
  rw [zero_add] at hh
  exact hh.congr (fun T => sub_add_cancel (modelSum ((a:ℝ)/q) T) _)

end GramSum
end

noncomputable section
namespace GramSum
open Complex MeasureTheory Filter

variable {y T : ℝ}

def rightTerm (y T : ℝ) (t : ℝ) :=
  (-logDeriv riemannZeta (pt sig t))*model sig y t*(w (t/T):ℂ)

lemma rightLog_bound (t : ℝ) : ‖logDeriv riemannZeta (pt sig t)‖ ≤ Ccoeff := by
  have hq : (fun n : ℕ => ‖(coeff n:ℂ)*waveProd t n‖)=coeff := by
    funext n
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (coeff_nn n),waveProd,osc_norm,mul_one]
  have hs : Summable (fun n : ℕ => ‖(coeff n:ℂ)*waveProd t n‖) := by
    rw [hq]
    exact coeff_sum
  rw [← norm_neg,neg_logDeriv_eq]
  calc
    _ ≤ ∑' n : ℕ, ‖(coeff n:ℂ)*waveProd t n‖ := norm_tsum_le_tsum_norm hs
    _ = Ccoeff := congrArg (fun f : ℕ → ℝ => ∑' n, f n) hq
lemma rightTerm_hasSum (y T t : ℝ) :
    HasSum (fun n : ℕ => (coeff n:ℂ)*rawTerm y T n t) (rightTerm y T t) := by
  rw [rightTerm,neg_logDeriv_eq]
  have hs : Summable (fun n : ℕ => (coeff n:ℂ)*waveProd t n) := by
    apply coeff_sum.of_norm_bounded
    intro n
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (coeff_nn n),waveProd,osc_norm,mul_one]
  exact ((hs.hasSum.mul_right (model sig y t)).mul_right (w (t/T):ℂ)).congr_fun
    (fun n => by unfold rawTerm; ring)

lemma raw_ms (y T : ℝ) (n : ℕ) : Measurable (rawTerm y T n) := by
  unfold rawTerm model modelAmp modelArg waveProd osc w
  fun_prop

lemma right_int (hy : 0 < y) (hT : 0 < T) :
    (∫ t in T..2*T, rightTerm y T t)/(2*(Real.pi:ℂ)*T) = modelSum y T := by
  let W := Set.Ioc T (2*T)
  let f (n : ℕ) (t : ℝ) := (coeff n:ℂ)*rawTerm y T n t
  let M := (2*heightScale y T)^(3/4:ℝ)
  have hM : 0 ≤ M := Real.rpow_nonneg (by unfold heightScale; positivity) _
  have hv : volume W ≠ ⊤ := by unfold W; rw [Real.volume_Ioc]; finiteness
  have hsum : HasSum (fun n => ∫ t in W, f n t) (∫ t in W, rightTerm y T t) := by
    apply MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ:=volume.restrict W) (F:=f) (fun n _ => coeff n*M)
    · exact fun n => (measurable_const.mul (raw_ms y T n)).aestronglyMeasurable
    · intro n
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t ht => ?_
      have htp := hT.trans ht.1
      change ‖(coeff n:ℂ)*rawTerm y T n t‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coeff_nn n)]
      refine mul_le_mul_of_nonneg_left ((raw_norm _ _ _ _ hy htp).trans ?_) (coeff_nn n)
      rw [modelAmp,sig,show (5/4:ℝ)-1/2=3/4 by norm_num]
      change (t/(2*Real.pi*y))^(3/4:ℝ) ≤ (2*(T/(2*Real.pi*y)))^(3/4:ℝ)
      have hd : 0 < 2*Real.pi*y := by positivity
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      exact (div_le_div_of_nonneg_right ht.2 hd.le).trans (le_of_eq (by ring))
    · exact Eventually.of_forall fun _ => coeff_sum.mul_right M
    · exact integrableOn_const hv
    · rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun t _ => rightTerm_hasSum y T t
  have hl : T ≤ 2*T := by linarith
  have hreg : HasSum (fun n : ℕ => ∫ t in T..2*T, f n t)
      (∫ t in T..2*T, rightTerm y T t) := by simpa only [intervalIntegral.integral_of_le hl,W] using hsum
  have hdiv := hreg.div_const (2*(Real.pi:ℂ)*T)
  have hrew : HasSum (fun n : ℕ => (factor y T:ℂ)*((coeff n:ℂ)*formalS y T n))
      ((∫ t in T..2*T, rightTerm y T t)/(2*(Real.pi:ℂ)*T)) := by
    apply hdiv.congr_fun
    intro n
    symm
    change (∫ t in T..2*T, (coeff n:ℂ)*rawTerm y T n t)/(2*(Real.pi:ℂ)*T) = _
    rw [intervalIntegral.integral_const_mul]
    rcases n.eq_zero_or_pos with h|h
    · simp [h,coeff_zero]
    rw [raw_int hy hT h,factor,ofReal_div,ofReal_mul,ofReal_ofNat]
    have ht : (T:ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
    have hp : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  exact hrew.tsum_eq.symm.trans (by rw [modelSum,tsum_mul_left])

end GramSum
end
