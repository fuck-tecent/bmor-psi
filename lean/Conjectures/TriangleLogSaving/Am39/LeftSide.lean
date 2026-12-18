import Conjectures.TriangleLogSaving.Am39.Kernel
import Conjectures.TriangleLogSaving.Am39.Reciprocal

noncomputable section
namespace GramLeft
open GramBase39 Complex Finset MeasureTheory ArithmeticFunction Filter
open scoped Topology

variable {y T t : ℝ}
def line : ℝ := -(1/4)
def X (y T : ℝ) := 2*Real.pi*y/T
def fac (y T : ℝ) := (X y T)^(3/4:ℝ)
def beta (y T : ℝ) (n : ℕ) := X y T / n
def rawTerm (y T : ℝ) (n : ℕ) (t : ℝ) := model line y t*waveProd (-t) n*(w (t/T):ℂ)
def oscCarry (y T : ℝ) (n : ℕ) := osc (-(T*beta y T n)-Real.pi/4)
def formalS (y T : ℝ) (n : ℕ) := oscCarry y T n*stationary (beta y T n) T
def lead (y T : ℝ) (n : ℕ) :=
  oscCarry y T n * (amp (beta y T n):ℂ)*fmain (beta y T n)/(scale T:ℂ)

lemma Xp (hy : 0 < y) (hT : 0 < T) : 0 < X y T := by unfold X; positivity
lemma XT (y : ℝ) (hT : 0 < T) : X y T*T = 2*Real.pi*y := div_mul_cancel₀ _ hT.ne'
lemma facp (hy : 0 < y) (hT : 0 < T) : 0 < fac y T := Real.rpow_pos_of_pos (Xp hy hT) _
lemma beta_pos (hy : 0 < y) (hT : 0 < T) {n : ℕ} (hn : 0 < n) : 0 < beta y T n :=
  div_pos (Xp hy hT) (by positivity)
lemma amp_formula (hy : 0 < y) (hT : 0 < T) {u : ℝ} (hu : 0 < u) :
    modelAmp line y (T*u) = fac y T *u^(-(3/4):ℝ) := by
  have hx := Xp hy hT
  rw [modelAmp,line,show -(1/4:ℝ)-1/2= -(3/4) by norm_num,
    show T*u/(2*Real.pi*y)= (X y T)⁻¹*u by unfold X;rw [inv_div];ring,
    Real.mul_rpow (by positivity) hu.le,Real.inv_rpow hx.le,Real.rpow_neg hx.le,inv_inv,fac]

lemma raw_eq {u : ℝ} (hy : 0 < y) (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (hu : u ∈ Set.Icc (1:ℝ) 2) :
    rawTerm y T n (T*u) =
      (fac y T:ℂ)*oscCarry y T n*intg amp (beta y T n) T u := by
  have hp : 0 < u := zero_lt_one.trans_le hu.1
  have hb := beta_pos hy hT hn
  have hx := Xp hy hT
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hphase : modelArg y (T*u)+T*u*Real.log n =
      -(T*beta y T n)-Real.pi/4+(T*phase (beta y T n) u) := by
    have he : T*u/(2*Real.pi*y)*n=u/beta y T n := by unfold beta X;field_simp
    have hlog : Real.log (T*u/(2*Real.pi*y))+Real.log n = Real.log (u/beta y T n) := by
      rw [← Real.log_mul (by positivity) hn'.ne',he]
    unfold modelArg phase
    linear_combination T*u*hlog
  rw [rawTerm,model,waveProd,neg_neg,mul_assoc (modelAmp line y (T*u):ℂ) (osc (modelArg y (T*u))) _,
    ← osc_add,intg,wav,amp_eq hu,A,amp_formula hy hT hp,oscCarry,
    hphase,osc_add,mul_div_cancel_left₀ _ hT.ne']
  push_cast
  ring

lemma raw_norm (y T t : ℝ) (n : ℕ) (hy : 0 < y) (ht : 0 < t) :
    ‖rawTerm y T n t‖ ≤ modelAmp line y t := by
  rw [rawTerm,norm_mul,norm_mul,model_norm hy ht,waveProd,osc_norm,mul_one,
    norm_real,Real.norm_eq_abs,abs_of_nonneg (w_bound _).1]
  exact mul_le_of_le_one_right (by unfold modelAmp; positivity) (w_bound _).2

lemma raw_int (hy : 0 < y) (hT : 0 < T) {n : ℕ} (hn : 0 < n) :
    (∫ t in T..2*T, rawTerm y T n t) = T*(fac y T:ℂ)*formalS y T n := by
  have h := intervalIntegral.integral_comp_mul_left (rawTerm y T n) hT.ne' (a:=1) (b:=2)
  rw [mul_one,mul_comm T 2,Complex.real_smul,Complex.ofReal_inv] at h
  rw [intervalIntegral.integral_congr (g:=fun u => (fac y T:ℂ)*oscCarry y T n*
        intg amp (beta y T n) T u)
        (fun u hu => raw_eq hy hT hn (by simpa only [Set.uIcc_of_le (by norm_num : (1:ℝ)≤2)] using hu)),
    intervalIntegral.integral_const_mul] at h
  have hT' : (T:ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
  unfold formalS stationary
  have hh := congrArg (fun z : ℂ => (T:ℂ)*z) h
  simp only [← mul_assoc,mul_inv_cancel₀ hT',one_mul] at hh
  rw [← hh]
  ring

lemma osc_beta (hy : 0 < y) (hT : 0 < T) {n : ℕ} (hn : 0 < n) :
    oscCarry y T n*fmain (beta y T n) =
      (Real.sqrt (2*Real.pi*beta y T n):ℂ)*GramRecip.curve (-y) n := by
  rw [oscCarry,fmain_eq (beta_pos hy hT hn)]
  rw [show osc (-(T*beta y T n)-Real.pi/4)*(↑(Real.sqrt (2*Real.pi*beta y T n))*osc (Real.pi/4)) =
    ↑(Real.sqrt (2*Real.pi*beta y T n))*(osc (-(T*beta y T n)-Real.pi/4)*osc (Real.pi/4)) by ring,
    ← osc_add,sub_add_cancel]
  congr 1
  rw [osc,GramRecip.curve,GramRecip.pulse,beta,
    ← mul_div_assoc,mul_comm T (X y T),XT y hT]
  push_cast
  congr 1
  ring

lemma amp_algebra (hy : 0 < y) (hT : 0 < T) {n : ℕ} (hn : 0 < n) :
    fac y T * ((n:ℝ)^(sig))⁻¹ * (beta y T n)^(-(3/4):ℝ) = (Real.sqrt (X y T))⁻¹ *
      Real.sqrt (beta y T n) := by
  have hx := Xp hy hT
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [fac,beta,Real.sqrt_div hx.le,← mul_div_assoc,inv_mul_cancel₀ (Real.sqrt_pos.mpr hx).ne',
    one_div,Real.div_rpow hx.le hn'.le,Real.rpow_neg hx.le,Real.rpow_neg hn'.le,
    div_inv_eq_mul,← Real.rpow_neg hn'.le]
  have he : (n:ℝ)^(-sig) * (n:ℝ)^(3/4:ℝ) = (Real.sqrt n)⁻¹ := by
    rw [← Real.rpow_add hn',show -sig+(3/4:ℝ)= -(1/2:ℝ) by norm_num [sig],
       Real.rpow_neg hn'.le,← Real.sqrt_eq_rpow]
  have hnn := Real.rpow_pos_of_pos hx (3/4:ℝ)
  rw [← he]
  field_simp

end GramLeft
end

noncomputable section
namespace GramLeft
open GramBase39 Complex Finset MeasureTheory ArithmeticFunction Filter
open scoped Topology Classical

variable {y T E : ℝ}

def midN (y T : ℝ) :=
  (Icc 1 ⌊2*X y T⌋₊).filter fun n => beta y T n ≤ (4:ℝ)
lemma mem_mid {n : ℕ} (hy : 0 < y) (hT : 0 < T) :
    n ∈ midN y T ↔ beta y T n ∈ Set.Icc (1/2:ℝ) 4 := by
  have hp := Xp hy hT
  rw [midN,mem_filter,mem_Icc,Set.mem_Icc,Nat.le_floor_iff (by positivity)]
  rcases n.eq_zero_or_pos with h|h
  · norm_num [h,beta]
  have hn : (0:ℝ) < n := by exact_mod_cast h
  rw [and_iff_right (show 1 ≤ n from h),beta,le_div_iff₀ hn]
  exact and_congr_left' (by constructor <;> intro hh <;> linarith)

lemma coeff_mid (hy : 0 < y) (hT : 0 < T) :
    ∑ n ∈ midN y T, coeff n ≤
      ((Real.log 4+4)*(2*X y T))/((X y T/4)^sig) := by
  have hx := Xp hy hT
  have hsub : midN y T ⊆ Ioc 0 ⌊2*X y T⌋₊ :=
    fun _ hn => mem_Ioc.mpr (mem_Icc.mp (mem_filter.mp hn).1)
  calc
    _ ≤ ∑ n ∈ midN y T, vonMangoldt n/((X y T/4)^sig) := by
      apply sum_le_sum
      intro n hn
      have hp : (0:ℝ) < n := by exact_mod_cast (mem_Ioc.mp (hsub hn)).1
      have hh := ((mem_mid hy hT).mp hn).2
      rw [beta,div_le_iff₀ hp] at hh
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by unfold sig; positivity)
        (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num [sig]))
    _ ≤ _ := by
      rw [← sum_div]
      apply div_le_div_of_nonneg_right _ (by unfold sig; positivity)
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => vonMangoldt_nonneg)).trans
        (Chebyshev.psi_le_const_mul_self (by positivity))

lemma lead_zero (hy : 0 < y) (hT : 0 < T) {n : ℕ}
    (hn : n ∉ GramRecip.box (X y T)) : lead y T n = 0 := by
  have h0 : amp (beta y T n) = 0 := by
    apply amp_support
    intro h
    rcases n.eq_zero_or_pos with hh|hh
    · norm_num [beta,hh] at h
    have hp : (0:ℝ) < n := by exact_mod_cast hh
    rw [Set.mem_Ioo,beta,lt_div_iff₀ hp,div_lt_iff₀ hp] at h
    exact hn ((GramRecip.mem_box (Xp hy hT)).mpr ⟨by linarith [h.2],by linarith [h.1]⟩)
  rw [lead,h0,ofReal_zero,mul_zero,zero_mul,zero_div]

lemma lead_sum (hy : 0 < y) (hT : 0 < T) :
    HasSum (fun n : ℕ => (coeff n:ℂ)*lead y T n)
      (∑ n ∈ GramRecip.box (X y T), (coeff n:ℂ)*lead y T n) := by
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [lead_zero hy hT hn,mul_zero]

def modelSum (y T : ℝ) := (fac y T:ℂ)*(∑' n : ℕ, (coeff n:ℂ)*formalS y T n)
def leadSum (y T : ℝ) :=
  (fac y T:ℂ)*(∑ n ∈ GramRecip.box (X y T), (coeff n:ℂ)*lead y T n)
def gain (y T : ℝ) := Real.sqrt (2*Real.pi)/(Real.sqrt (X y T)*Real.sqrt T)

lemma lead_real (hy : 0 < y) (hT : 0 < T) {n : ℕ} (hn : n ∈ GramRecip.box (X y T)) :
    fac y T * coeff n * amp (beta y T n) * Real.sqrt (2*Real.pi*beta y T n)/scale T =
      gain y T * (vonMangoldt n * GramRecip.kernel (X y T/n)) := by
  have hp : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
  have hp' : (0:ℝ) < n := by exact_mod_cast hp
  obtain ⟨hl,hu⟩ := (GramRecip.mem_box (Xp hy hT)).mp hn
  have hb : beta y T n ∈ Set.Icc (1:ℝ) 2 :=
    ⟨(one_le_div hp').mpr hu,(div_le_iff₀ hp').mpr (by linarith)⟩
  rw [amp_eq hb,A,coeff,div_eq_mul_inv (vonMangoldt n),Real.sqrt_mul (by positivity)]
  change _ = gain y T * (vonMangoldt n * (beta y T n*w (beta y T n)))
  calc
    _ = (fac y T * ((n:ℝ)^sig)⁻¹ * (beta y T n)^(-(3/4):ℝ)) *
      (vonMangoldt n * w (beta y T n) * Real.sqrt (2*Real.pi)*Real.sqrt (beta y T n))/scale T := by ring
    _ = _ := by
      rw [amp_algebra hy hT hp,gain,scale]
      have hsq := Real.mul_self_sqrt (beta_pos hy hT hp).le
      linear_combination ((Real.sqrt (X y T))⁻¹ * vonMangoldt n * w (beta y T n) *
        Real.sqrt (2*Real.pi)/Real.sqrt T) * hsq

lemma lead_eq (hy : 0 < y) (hT : 0 < T) :
    leadSum y T = (gain y T:ℂ)*GramRecip.Fsum (X y T) y := by
  rw [leadSum,GramRecip.Fsum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro n hn
  have hp : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
  rw [lead,show oscCarry y T n*↑(amp (beta y T n))*fmain (beta y T n) =
    ↑(amp (beta y T n))*(oscCarry y T n*fmain (beta y T n)) by ring,osc_beta hy hT hp]
  have he := congrArg (fun z : ℝ => (z:ℂ)) (lead_real hy hT hn)
  push_cast at he ⊢
  linear_combination GramRecip.curve (-y) n * he

end GramLeft
end

noncomputable section
namespace GramLeft
open GramBase39 Complex Finset MeasureTheory Filter ArithmeticFunction
open scoped Topology Classical

variable {y T E : ℝ}

lemma formalS_bd (y T : ℝ) (n : ℕ) : ‖formalS y T n‖ ≤ 2 := by
  rw [formalS,oscCarry,norm_mul,osc_norm,one_mul,stationary]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=1) (b:=2)
    (C:=2) (f:=intg amp (beta y T n) T) (fun x _ => by
      rw [intg,norm_mul,wav,osc_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact amp_bd x)
  exact h.trans (by norm_num)

lemma formal_sum (y T : ℝ) : Summable (fun n : ℕ => (coeff n:ℂ)*formalS y T n) := by
  refine Summable.of_norm_bounded (Summable.mul_right 2 coeff_sum) fun n => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coeff_nn n)]
  exact mul_le_mul_of_nonneg_left (formalS_bd y T n) (coeff_nn n)

lemma model_err_sum (hy : 0 < y) (hT : 0 < T) (hE : 0 ≤ E)
    (hs : ∀ b ∈ Set.Icc (1/2:ℝ) 4,
      ‖(scale T:ℂ)*stationary b T-(amp b:ℂ)*fmain b‖ ≤ E) :
    ‖modelSum y T-leadSum y T‖ ≤ fac y T *
      ((outsideC/T)*Ccoeff + (E/scale T)*((Real.log 4+4)*(2*X y T))/((X y T/4)^sig)) := by
  have hp := scale_pos hT
  have hf : 0 ≤ fac y T := by exact (facp hy hT).le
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
      rw [formalS,oscCarry,norm_mul,osc_norm,one_mul,mul_comm (outsideC/T)]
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

def leftTerm (y T : ℝ) (t : ℝ) :=
  (-logDeriv riemannZeta (pt sig (-t)))*model line y t*(w (t/T):ℂ)

lemma leftTerm_hasSum (y T t : ℝ) :
    HasSum (fun n : ℕ => (coeff n:ℂ)*rawTerm y T n t) (leftTerm y T t) := by
  rw [leftTerm,neg_logDeriv_eq]
  have hs : Summable (fun n : ℕ => (coeff n:ℂ)*waveProd (-t) n) := by
    apply coeff_sum.of_norm_bounded
    intro n
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (coeff_nn n),waveProd,osc_norm,mul_one]
  exact ((hs.hasSum.mul_right (model line y t)).mul_right (w (t/T):ℂ)).congr_fun
    (fun n => by unfold rawTerm; ring)

lemma raw_ms (y T : ℝ) (n : ℕ) : Measurable (rawTerm y T n) := by
  unfold rawTerm model modelAmp modelArg waveProd osc w
  fun_prop

lemma left_int (hy : 0 < y) (hT : 0 < T) :
    (∫ t in T..2*T, leftTerm y T t)/(T:ℂ) = modelSum y T := by
  let W := Set.Ioc T (2*T)
  let f (n : ℕ) (t : ℝ) := (coeff n:ℂ)*rawTerm y T n t
  let M := fac y T
  have hM : 0 ≤ M := (facp hy hT).le
  have hv : volume W ≠ ⊤ := by unfold W; rw [Real.volume_Ioc]; finiteness
  have hsum : HasSum (fun n => ∫ t in W, f n t) (∫ t in W, leftTerm y T t) := by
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
      have he : T*(t/T)=t := by field_simp
      have hh := amp_formula hy hT (by positivity : 0 < t/T)
      rw [he] at hh
      rw [hh]
      exact mul_le_of_le_one_right hM (Real.rpow_le_one_of_one_le_of_nonpos
        ((one_le_div hT).mpr ht.1.le) (by norm_num))
    · exact Eventually.of_forall fun _ => coeff_sum.mul_right M
    · exact integrableOn_const hv
    · rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun t _ => leftTerm_hasSum y T t
  have hl : T ≤ 2*T := by linarith
  have hreg : HasSum (fun n : ℕ => ∫ t in T..2*T, f n t)
      (∫ t in T..2*T, leftTerm y T t) := by simpa only [intervalIntegral.integral_of_le hl,W] using hsum
  have hdiv := hreg.div_const (T:ℂ)
  have hrew : HasSum (fun n : ℕ => (fac y T:ℂ)*((coeff n:ℂ)*formalS y T n))
      ((∫ t in T..2*T, leftTerm y T t)/(T:ℂ)) := by
    apply hdiv.congr_fun
    intro n
    symm
    change (∫ t in T..2*T, (coeff n:ℂ)*rawTerm y T n t)/(T:ℂ) = _
    rw [intervalIntegral.integral_const_mul]
    rcases n.eq_zero_or_pos with h|h
    · simp [h,coeff_zero]
    rw [raw_int hy hT h]
    have ht : (T:ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
    field_simp
  exact hrew.tsum_eq.symm.trans (by rw [modelSum,tsum_mul_left])

end GramLeft
end

noncomputable section
namespace GramLeft
open GramBase39 Complex Finset MeasureTheory ArithmeticFunction Filter
open scoped Topology

structure Win (y T : ℝ) : Prop where
  ht : 200 ≤ T
  ylo : T ≤ y
  yhi : y ≤ T^2

def R (T : ℝ) := T^(3/4:ℝ)
def Fconst : ℝ := 8^(3/4:ℝ)

variable {y T t E : ℝ}

namespace Win
lemma tp (b : Win y T) : 0 < T := by linarith [b.ht]
lemma yp (b : Win y T) : 0 < y := b.tp.trans_le b.ylo
lemma xp (b : Win y T) : 0 < X y T := Xp b.yp b.tp
lemma lower (b : Win y T) : 6 ≤ X y T := by
  rw [X,le_div_iff₀ b.tp]
  nlinarith [b.ylo,b.yp,Real.pi_gt_three]
lemma upper (b : Win y T) : X y T ≤ 8*T := by
  rw [X,div_le_iff₀ b.tp]
  nlinarith [b.yhi,b.yp,Real.pi_le_four]
lemma sqrt_bd (b : Win y T) : Real.sqrt (X y T) ≤ 3*Real.sqrt T := by
  nlinarith [Real.sq_sqrt b.xp.le,Real.sq_sqrt b.tp.le,Real.sqrt_nonneg T,b.tp,b.upper]
lemma fac_bd (b : Win y T) : fac y T ≤ Fconst * R T := by
  rw [fac,Fconst,R,← Real.mul_rpow (by norm_num) b.tp.le]
  exact Real.rpow_le_rpow b.xp.le b.upper (by norm_num)
lemma rp (b : Win y T) : 1 ≤ R T :=
  Real.one_le_rpow (by linarith [b.ht]) (by norm_num)
lemma Rp (b : Win y T) : 0 < R T := one_pos.trans_le b.rp
lemma fp (b : Win y T) : 0 < fac y T := facp b.yp b.tp
lemma ly (b : Win y T) : Real.log y ≤ 2*Real.log T := by
  simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log b.yp b.yhi
lemma lt0 (b : Win y T) : 0 ≤ Real.log T := Real.log_nonneg (by linarith [b.ht])
lemma ly0 (b : Win y T) : 0 ≤ Real.log y := Real.log_nonneg (by linarith [b.ht,b.ylo])
end Win

lemma fcp : 0 < Fconst := by unfold Fconst;positivity
lemma ocp : 0 < outsideC := div_pos (by linarith [ampD_pos]) (Real.log_pos (by norm_num))

def mainC := (Real.log 4+4)*2*(4:ℝ)^sig
lemma mainCp : 0 < mainC := by unfold mainC;positivity [Real.log_pos (by norm_num : (1:ℝ)<4)]

lemma mid_factor (b : Win y T) (E : ℝ) :
    fac y T*((E/scale T)*((Real.log 4+4)*(2*X y T))/((X y T/4)^sig)) =
      mainC*E*(Real.sqrt (X y T)/Real.sqrt T) := by
  have hp := b.xp
  let U := X y T
  have hU : 0 < U := hp
  have hpow : U^(3/4:ℝ)*U/(U^sig)=Real.sqrt U := by
    conv_lhs => lhs;rhs;rw [← Real.rpow_one U]
    rw [← Real.rpow_add hU,← Real.rpow_sub hU,Real.sqrt_eq_rpow]
    norm_num [sig]
  unfold fac mainC scale
  rw [Real.div_rpow hp.le (by norm_num),div_div_eq_mul_div]
  change U^(3/4:ℝ) * (E / Real.sqrt T * ((Real.log 4+4)*(2*U)) * 4^sig / U^sig) =
    (Real.log 4+4)*2*4^sig*E*(Real.sqrt U/Real.sqrt T)
  rw [← hpow]
  ring

lemma model_minus (b : Win y T) (he : 0 ≤ E)
    (hs : ∀ z ∈ Set.Icc (1/2:ℝ) 4,
      ‖(scale T:ℂ)*stationary z T-(amp z:ℂ)*fmain z‖ ≤ E) :
    ‖modelSum y T-leadSum y T‖ ≤ fac y T * ((outsideC/T)*Ccoeff) + mainC*E*3 := by
  have h := model_err_sum b.yp b.tp he hs
  rw [mul_add,mid_factor b] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (Real.sqrt_pos.mpr b.tp)).mpr b.sqrt_bd) (mul_nonneg mainCp.le he)))

def Cancel : Prop := ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ T : ℝ in atTop, ∀ Y : ℝ, T ≤ Y → Y ≤ T^2 →
      ∀ X : ℝ, X*T = 2*Real.pi*Y → ‖GramRecip.Fsum X Y‖ ≤ ε*Real.sqrt X*Real.sqrt T

lemma lead_bd (b : Win y T) (_he : 0 ≤ E)
    (hs : ‖GramRecip.Fsum (X y T) y‖ ≤ E*Real.sqrt (X y T)*Real.sqrt T) :
    ‖leadSum y T‖ ≤ Real.sqrt (2*Real.pi)*E := by
  have hx := Real.sqrt_pos.mpr b.xp
  have ht := Real.sqrt_pos.mpr b.tp
  have hh : 0 ≤ gain y T := by unfold gain;positivity
  rw [lead_eq b.yp b.tp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh]
  exact (mul_le_mul_of_nonneg_left hs hh).trans_eq (by unfold gain;field_simp)

def Ec := Real.sqrt (2*Real.pi)+3*mainC
lemma Ecp : 0 < Ec := by unfold Ec; positivity [mainCp]
def Ltail := Fconst*(outsideC*Ccoeff)
lemma Ltail_nn : 0 ≤ Ltail := by unfold Ltail; positivity [fcp,ocp,Ccoeff_nn]

lemma model_bound (hh : Cancel) (he : 0 < E) :
    ∀ᶠ T : ℝ in atTop, ∀ y : ℝ, Win y T →
      ‖∫ t in T..2*T, leftTerm y T t‖ ≤ Ltail*R T + Ec*E*T := by
  obtain ⟨U,_,hs⟩ := stationary_uniform E he
  filter_upwards [eventually_ge_atTop U, hh he] with T ht hv
  intro y b
  have h₁ := lead_bd b he.le (hv y b.ylo b.yhi (X y T) (XT y b.tp))
  have h₂ := model_minus b he.le (hs T ht)
  have h₃ := norm_le_norm_sub_add (modelSum y T) (leadSum y T)
  have hl := left_int b.yp b.tp
  have hh₁ : ‖∫ t in T..2*T, leftTerm y T t‖ = ‖modelSum y T‖*T := by
    rw [← hl,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos b.tp,div_mul_cancel₀ _ b.tp.ne']
  rw [hh₁]
  calc
    _ ≤ (fac y T * ((outsideC/T)*Ccoeff) + mainC*E*3 + Real.sqrt (2*Real.pi)*E)*T :=
      mul_le_mul_of_nonneg_right (h₃.trans (add_le_add h₂ h₁)) b.tp.le
    _ = fac y T * (outsideC*Ccoeff) + Ec*E*T := by
      have ht' := b.tp
      unfold Ec
      field_simp;ring
    _ ≤ _ := add_le_add ((mul_le_mul_of_nonneg_right b.fac_bd (mul_nonneg ocp.le Ccoeff_nn)).trans_eq
      (by unfold Ltail;ring)) le_rfl

end GramLeft
end

noncomputable section
namespace GramLeft
open GramBase39 Complex MeasureTheory Filter

variable {y T t : ℝ}

lemma right_beyond (b : Win y T) {n : ℕ} (hn : 0 < n) :
    GramBase39.beta y T n ∉ Set.Icc (1/2:ℝ) 4 := by
  intro h
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx := le_mul_of_one_le_right b.xp.le hn'
  rw [show X y T*n=GramBase39.beta y T n by unfold X GramBase39.beta;ring] at hx
  linarith [h.2,b.lower]

lemma right_model_bd (b : Win y T) :
    ‖∫ t in T..2*T, rightTerm y T t‖ ≤ outsideC*Ccoeff := by
  have ht := b.tp
  have hx := b.xp
  have hU := height_pos b.yp ht
  have hU1 : heightScale y T ≤ 1 := by
    rw [heightScale,div_le_one (by positivity [b.yp])]
    nlinarith [b.ylo,b.yp,Real.pi_gt_three]
  have hf := Real.rpow_le_one hU.le hU1 (by norm_num : (0:ℝ)≤3/4)
  have hs : ‖∑' n : ℕ, (coeff n:ℂ)*GramBase39.formalS y T n‖ ≤ outsideC/T*Ccoeff := by
    have h₁ (n : ℕ) : ‖(coeff n:ℂ)*GramBase39.formalS y T n‖ ≤ outsideC/T*coeff n := by
      rcases n.eq_zero_or_pos with hn|hn
      · simp [hn,coeff_zero]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coeff_nn n),
        GramBase39.formalS,norm_mul,osc_norm,one_mul,mul_comm (outsideC/T)]
      exact mul_le_mul_of_nonneg_left (GramBase39.outside_bd
        (GramBase39.beta_pos b.yp ht hn) ht (right_beyond b hn)) (coeff_nn n)
    exact (GramBase39.formal_sum y T).hasSum.norm_le_of_bounded
      (coeff_sum.hasSum.mul_left (outsideC/T)) h₁
  have hm : ‖∫ t in T..2*T, rightTerm y T t‖ / (2*Real.pi*T) =
      ‖GramBase39.modelSum y T‖ := by
    rw [← right_int b.yp ht,norm_div,norm_mul,norm_mul,norm_ofNat,norm_real,norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos ht]
  have hp : 0 < factor y T := by unfold factor;positivity
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2*Real.pi*T)).mp
  rw [hm,GramBase39.modelSum,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,factor]
  exact (mul_le_mul (div_le_div_of_nonneg_right hf (by positivity : 0 ≤ 2*Real.pi))
    hs (norm_nonneg _) (by positivity)).trans_eq (by ring)

lemma left_zero_bd (b : Win y T) :
    ‖∫ t in T..2*T, rawTerm y T 1 t‖ ≤ fac y T*outsideC := by
  have hb : beta y T 1 ∉ Set.Icc (1/2:ℝ) 4 := by
    rw [beta,Nat.cast_one,div_one]
    intro h
    linarith [b.lower,h.2]
  rw [raw_int b.yp b.tp one_pos,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos b.tp,abs_of_pos b.fp,formalS,
    norm_mul,oscCarry,osc_norm,one_mul]
  exact (mul_le_mul_of_nonneg_left (outside_bd (beta_pos b.yp b.tp one_pos) b.tp hb)
    (mul_pos b.tp b.fp).le).trans_eq (by have := b.tp; field_simp)

end GramLeft
end

noncomputable section
namespace GramEdges
open GramBase39
open Complex Filter MeasureTheory
open scoped Topology

variable {y T t x : ℝ}

def integrand (y T : ℝ) (z : ℂ) := (-logDeriv riemannZeta z)*CW y T z

def verticalInt (y T x l r : ℝ) := ∫ t in l..r, integrand y T (pt x t)

def horizontalInt (y T t : ℝ) := ∫ x in (-(1/4):ℝ)..(5/4), integrand y T (pt x t)

def dY (y : ℝ) := 2*Real.pi*y
def rightC (_y : ℝ) := (16:ℝ)^(3/4:ℝ)
def wC := (5*Real.pi)^4
abbrev htBig := GramLeft.Win
def htime (T t : ℝ) := t ∈ Set.Icc (T-1) (2*T+1)
def hsig (x : ℝ) := x ∈ Set.Icc (-(1/4):ℝ) (5/4)

lemma dYp (hy : 0 < y) : 0 < dY y := by unfold dY; positivity
lemma rc_nn (_hy : 0 < y) : 0 ≤ rightC y := by unfold rightC; positivity
lemma ht_pos (hb : htBig y T) : 0 < T := by linarith [hb.ht]
lemma htime_low (hb : htBig y T) (ht : htime T t) : T/2 ≤ t := by linarith [hb.ht,ht.1]
lemma htime_high (hb : htBig y T) (ht : htime T t) : t ≤ 3*T := by linarith [hb.ht,ht.2]
lemma htime_96 (hb : htBig y T) (ht : htime T t) : 96 ≤ t := by linarith [hb.ht,ht.1]
lemma htime_pos (hb : htBig y T) (ht : htime T t) : 0 < t := by linarith [htime_96 hb ht]
lemma gr (hb : htBig y T) (ht : htime T t) : 192/t ≤ 2 :=
  (div_le_iff₀ (htime_pos hb ht)).mpr (by linarith [htime_96 hb ht])

lemma broad (hx : hsig x) : x ∈ Set.Icc (-(3/2):ℝ) (5/4) :=
  ⟨by linarith [hx.1],hx.2⟩

lemma amp_gen (hy : 0 < y) (hb : htBig y T) (ht : htime T t) (hx : hsig x) :
    modelAmp x y t ≤ rightC y * T^(3/4:ℝ) := by
  have hd := dYp hy
  have hp := htime_pos hb ht
  have ht' := htime_low hb ht
  have hbase : 1 ≤ dY y/t := (one_le_div hp).mpr (by
    unfold dY; nlinarith [htime_high hb ht,hb.ylo,Real.pi_gt_three])
  have hu : dY y/t ≤ 16*T := (div_le_iff₀ hp).mpr (by
    unfold dY; nlinarith [hb.yhi,Real.pi_le_four,hb.tp])
  change (t/dY y)^(x-1/2) ≤ _
  rw [show x-1/2= -(1/2-x) by ring,Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity),inv_div]
  calc
    _ ≤ (dY y/t)^(3/4:ℝ) := Real.rpow_le_rpow_of_exponent_le hbase (by linarith [hx.1])
    _ ≤ (16*T)^(3/4:ℝ) := Real.rpow_le_rpow (by positivity) hu (by norm_num)
    _ = _ := Real.mul_rpow (by norm_num) hb.tp.le

lemma multiplier_bd (hy : 0 < y) (hb : htBig y T) (ht : htime T t) (hx : hsig x) :
    ‖multiplier y (pt x t)‖ ≤ 3*modelAmp x y t := by
  have ha : 0 ≤ modelAmp x y t := Real.rpow_nonneg (by positivity [htime_pos hb ht]) _
  have he := norm_le_norm_sub_add (multiplier y (pt x t)) (model x y t)
  rw [model_norm hy (htime_pos hb ht)] at he
  have hh := model_err (htime_96 hb ht) hy (broad hx)
  linarith [mul_le_mul_of_nonneg_left (gr hb ht) ha]

lemma near_sin (hb : htBig y T) (hx : hsig x)
    (ht : |t-T| ≤ 1 ∨ |t-2*T| ≤ 1) :
    ‖sinWin T (pt x t)‖ ≤ wC/T^4 := by
  have hT := ht_pos hb
  let u := Real.pi*(t/T-1)
  let d : ℂ := I*(Real.pi*(1/2-x)/T:ℝ)
  have hd : ‖d‖ ≤ 2*Real.pi/T := by
    unfold d
    rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_div,abs_mul,
      abs_of_pos hT,abs_of_pos Real.pi_pos]
    apply div_le_div_of_nonneg_right _ hT.le
    have hh : |1/2-x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1,hx.2],by linarith [hx.1,hx.2]⟩
    linarith [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
  have hd1 : ‖d‖ ≤ 1 := hd.trans ((div_le_one hT).mpr (by linarith [hb.ht,Real.pi_le_four]))
  have hu : ‖sin (u:ℂ)‖ ≤ Real.pi/T := by
    rw [← ofReal_sin,Complex.norm_real,Real.norm_eq_abs]
    rcases ht with ht|ht
    · refine Real.abs_sin_le_abs.trans ?_
      rw [show u=Real.pi*(t-T)/T by unfold u; field_simp,abs_div,abs_mul,
        abs_of_pos hT,abs_of_pos Real.pi_pos]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right Real.pi_pos.le ht) hT.le
    · have he : u = Real.pi*(t-2*T)/T + Real.pi := by unfold u; field_simp; ring
      rw [he,Real.sin_add_pi,abs_neg]
      refine Real.abs_sin_le_abs.trans ?_
      rw [abs_div,abs_mul,abs_of_pos hT,abs_of_pos Real.pi_pos]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right Real.pi_pos.le ht) hT.le
  have hnorm := norm_le_norm_sub_add (sin ((u:ℂ)+d)) (sin (u:ℂ))
  have h1 := waveL u hd1
  have hr : 2*Real.pi/T = 2*(Real.pi/T) := by ring
  rw [hr] at hd
  have h : ‖sin ((u:ℂ)+d)‖ ≤ 5*Real.pi/T := by
    rw [show 5*Real.pi/T=5*(Real.pi/T) by ring]
    linarith only [hnorm,h1,hd,hu]
  rw [sinWin,swArg_eq hT,norm_pow,wC,← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 4

end GramEdges
end
noncomputable section
namespace GramEdges
open GramBase39
open Complex MeasureTheory Filter
open scoped Topology

variable {y T t l r x C : ℝ}

def rcPow (y T : ℝ) := rightC y * T^(3/4:ℝ)

lemma rcPow_nn (hy : 0 < y) (hb : htBig y T) : 0 ≤ rcPow y T :=
  mul_nonneg (rc_nn hy) (Real.rpow_nonneg (ht_pos hb).le _)

lemma rcPow_le (hy : 0 < y) (hb : htBig y T) : rcPow y T ≤ rightC y*T := by
  unfold rcPow
  apply mul_le_mul_of_nonneg_left _ (rc_nn hy)
  have hh : (1:ℝ) ≤ T := by linarith [hb.ht]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh (by norm_num : (3/4:ℝ)≤1)

lemma right_point_bd (hy : 0 < y) (hb : htBig y T) (ht : htime T t) :
    ‖integrand y T (pt sig t)‖ ≤ 24*Ccoeff*rcPow y T := by
  have hx : hsig sig := by constructor <;> norm_num [sig]
  have hwin := win_bd (T:=T) (t:=t) (by linarith [hb.ht]) (broad hx)
  have hmul := (multiplier_bd hy hb ht hx).trans
    (mul_le_mul_of_nonneg_left (amp_gen hy hb ht hx) (by norm_num))
  rw [integrand,CW,norm_mul,norm_neg,norm_mul]
  exact ((mul_le_mul (rightLog_bound _) (mul_le_mul hmul hwin (norm_nonneg _)
      (mul_nonneg (by norm_num : (0:ℝ)≤3) (rcPow_nn hy hb))) (by positivity) Ccoeff_nn)).trans (le_of_eq (by unfold rcPow; ring))

def rightErr (y T t : ℝ) := integrand y T (pt sig t)-rightTerm y T t
def reC := 3072+160*Real.pi

lemma recip_time (hb : htBig y T) (ht : htime T t) : 192/t ≤ 384/T :=
  (div_le_div_iff₀ (htime_pos hb ht) (ht_pos hb)).mpr
    (by linarith [htime_low hb ht])

lemma right_err_pt (hy : 0 < y) (hb : htBig y T) (ht : htime T t) :
    ‖rightErr y T t‖ ≤ Ccoeff*reC*rcPow y T/T := by
  have hx : hsig sig := by constructor <;> norm_num [sig]
  have h := model_err (htime_96 hb ht) hy (broad hx)
  have ha := amp_gen hy hb ht hx
  have hw := win_bd (T:=T) (t:=t) (by linarith [hb.ht]) (broad hx)
  have hn := win_err (T:=T) (t:=t) (by linarith [hb.ht]) (broad hx)
  let z := pt sig t
  have he : rightErr y T t = (-logDeriv riemannZeta z)*(
        (multiplier y z-model sig y t)*sinWin T z +
        model sig y t*(sinWin T z-(w (t/T):ℂ))) := by
    unfold rightErr integrand CW rightTerm z; ring
  have hbase := rcPow_nn hy hb
  have hmp : ‖multiplier y z-model sig y t‖ ≤ rcPow y T*(384/T) :=
    h.trans (mul_le_mul ha (recip_time hb ht) (by positivity [htime_pos hb ht]) hbase)
  have hadd : ‖(multiplier y z-model sig y t)*sinWin T z +
        model sig y t*(sinWin T z-(w (t/T):ℂ))‖ ≤
        (rcPow y T*(384/T))*8+rcPow y T*(160*Real.pi/T) := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,model_norm hy (htime_pos hb ht)]
    exact add_le_add
      (mul_le_mul hmp hw (norm_nonneg _) (by positivity [ht_pos hb]))
      (mul_le_mul ha hn (norm_nonneg _) hbase)
  rw [he,norm_mul,norm_neg]
  refine (mul_le_mul (rightLog_bound _) hadd (norm_nonneg _) Ccoeff_nn).trans (le_of_eq ?_)
  unfold reC
  ring

lemma horizontal_pt (hy : 0 < y) (hb : htBig y T) (ht : htime T t) (hx : hsig x) (hC : 0 ≤ C)
    (hn : |t-T| ≤ 1 ∨ |t-2*T| ≤ 1)
    (hh : ‖logDeriv riemannZeta (pt x t)‖ ≤ C*(2+|t|)^2) :
    ‖integrand y T (pt x t)‖ ≤ 48*C*rightC y*wC := by
  have hT := ht_pos hb
  have hlog : ‖logDeriv riemannZeta (pt x t)‖ ≤ C*(4*T)^2 := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hC
    rw [abs_of_pos (htime_pos hb ht)]
    exact pow_le_pow_left₀ (by positivity [htime_pos hb ht]) (by linarith [htime_high hb ht,hb.ht]) 2
  have hmul := (multiplier_bd hy hb ht hx).trans
    (mul_le_mul_of_nonneg_left ((amp_gen hy hb ht hx).trans (rcPow_le hy hb)) (by norm_num))
  have hw := near_sin hb hx hn
  rw [integrand,CW,norm_mul,norm_neg,norm_mul]
  apply (mul_le_mul hlog (mul_le_mul hmul hw (norm_nonneg _)
      (by positivity [rc_nn hy])) (by positivity) (by positivity)).trans
  rw [show C*(4*T)^2*(3*(rightC y*T)*(wC/T^4))=48*C*rightC y*wC/T by
    field_simp [hT.ne']; ring]
  exact div_le_self (by unfold wC; positivity [rc_nn hy]) (by linarith [hb.ht])

end GramEdges
end
noncomputable section
namespace GramEdges
open GramBase39
open Complex MeasureTheory Filter
open scoped Topology

variable {y T l r t C : ℝ}

lemma right_Zeta_an (t : ℝ) :
    AnalyticAt ℂ riemannZeta (pt sig t) ∧ riemannZeta (pt sig t) ≠ 0 := by
  have hr : 1 < (pt sig t).re := by rw [pt_re,sig]; norm_num
  have hne : pt sig t ≠ 1 := by
    intro h
    rw [h,Complex.one_re] at hr
    exact (lt_irrefl _ hr)
  exact ⟨analyticOn_riemannZeta (pt sig t) hne,riemannZeta_ne_zero_of_one_le_re hr.le⟩

lemma right_cont (y T : ℝ) : ContinuousOn (fun t => integrand y T (pt sig t)) (Set.Ioi 0) := by
  intro t ht
  have hz : 0 < (pt sig t).im := by
    rw [pt_im]
    exact Set.mem_Ioi.mp ht
  obtain ⟨ha,hn⟩ := right_Zeta_an t
  have hA : AnalyticAt ℂ (integrand y T) (pt sig t) := (((ha.deriv.div ha hn).neg).mul (CW_an y T hz))
  have hpt : ContinuousAt (pt sig) t := by unfold pt; fun_prop
  exact ((hA.continuousAt.comp hpt)).continuousWithinAt

lemma right_model_cont {y : ℝ} (hy : 0 < y) (T : ℝ) :
    ContinuousOn (rightTerm y T) (Set.Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := ht
  obtain ⟨ha,hn⟩ := right_Zeta_an t
  have hpt : ContinuousAt (pt sig) t := by unfold pt; fun_prop
  have hl : ContinuousAt (fun t => -logDeriv riemannZeta (pt sig t)) t :=
    (AnalyticAt.continuousAt ((ha.deriv.div ha hn).neg)).comp hpt
  have hd : (t/(2*Real.pi*y)) ≠ 0 := by positivity
  have hfrac : ContinuousAt (fun t : ℝ => t/(2*Real.pi*y)) t := by fun_prop
  have hlog : ContinuousAt (fun t : ℝ => Real.log (t/(2*Real.pi*y))) t :=
    (Real.continuousAt_log hd).comp (f:=fun v : ℝ => v/(2*Real.pi*y)) (x:=t) hfrac
  have hamp : ContinuousAt (modelAmp sig y) t := by
    unfold modelAmp
    exact (continuousAt_id.div_const _).rpow_const (Or.inl hd)
  have harg : ContinuousAt (modelArg y) t := by
    unfold modelArg
    exact ((continuousAt_id.mul hlog).sub continuousAt_id).sub continuousAt_const
  have ho' : ContinuousAt osc (modelArg y t) := by unfold osc; fun_prop
  have hm : ContinuousAt (model sig y) t :=
    ((Complex.continuous_ofReal.continuousAt.comp hamp)).mul (ho'.comp harg)
  have hw : ContinuousAt (fun t : ℝ => (w (t/T):ℂ)) t := by unfold w; fun_prop
  exact ((hl.mul hm).mul hw).continuousWithinAt

lemma integrable_of_cts_pos {f : ℝ → ℂ} (h : ContinuousOn f (Set.Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact h.mono fun _ ht => ha.trans_le ht.1

lemma right_int_err (hy : 0 < y) (hb : htBig y T)
    (hl : l ∈ Set.Icc (T-1) T) (hr : r ∈ Set.Icc (2*T) (2*T+1)) :
    ‖verticalInt y T sig l r - ∫ t in T..2*T, rightTerm y T t‖ ≤ Ccoeff*(48+reC)*rcPow y T := by
  have hT := ht_pos hb
  have hTl : T ≤ 2*T := by linarith
  have hlp : 0 < l := by linarith [hb.ht,hl.1]
  have hs₁ := integrable_of_cts_pos (right_cont y T) hlp hl.2
  have hs₂ := integrable_of_cts_pos (right_cont y T) hT hTl
  have hs₃ := integrable_of_cts_pos (right_cont y T) (by linarith) hr.1
  have hs₄ := integrable_of_cts_pos (right_model_cont hy T) hT hTl
  have he : verticalInt y T sig l r - (∫ t in T..2*T, rightTerm y T t) =
       verticalInt y T sig l T + (∫ t in T..2*T, rightErr y T t) + verticalInt y T sig (2*T) r := by
    have h₁ := intervalIntegral.integral_add_adjacent_intervals hs₁ hs₂
    have h₂ := intervalIntegral.integral_add_adjacent_intervals (hs₁.trans hs₂) hs₃
    simp only [verticalInt,rightErr,intervalIntegral.integral_sub hs₂ hs₄]
    linear_combination -h₁-h₂
  have hb₁ : ‖verticalInt y T sig l T‖ ≤ 24*Ccoeff*rcPow y T := by
    unfold verticalInt
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => by
        rw [Set.uIoc_of_le hl.2] at ht
        exact right_point_bd hy hb ⟨hl.1.trans ht.1.le,by linarith [ht.2]⟩)).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hl.2)]
    exact mul_le_of_le_one_right (by positivity [Ccoeff_nn,rcPow_nn hy hb]) (by linarith [hl.1])
  have hb₂ : ‖verticalInt y T sig (2*T) r‖ ≤ 24*Ccoeff*rcPow y T := by
    unfold verticalInt
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => by
        rw [Set.uIoc_of_le hr.1] at ht
        exact right_point_bd hy hb ⟨by linarith [ht.1],ht.2.trans hr.2⟩)).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
    exact mul_le_of_le_one_right (by positivity [Ccoeff_nn,rcPow_nn hy hb]) (by linarith [hr.2])
  have hb₃ : ‖∫ t in T..2*T, rightErr y T t‖ ≤ Ccoeff*reC*rcPow y T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => by
        rw [Set.uIoc_of_le hTl] at ht
        exact right_err_pt hy hb ⟨by linarith [ht.1],by linarith [ht.2]⟩)).trans ?_
    rw [show 2*T-T=T by ring,abs_of_pos hT,div_mul_cancel₀ _ hT.ne']
  rw [he]
  linarith [norm_add_le (verticalInt y T sig l T+(∫ t in T..2*T, rightErr y T t)) (verticalInt y T sig (2*T) r),
    norm_add_le (verticalInt y T sig l T) (∫ t in T..2*T, rightErr y T t)]

lemma H_int_bd (hy : 0 < y) (hb : htBig y T) (ht : htime T t) (hC : 0 ≤ C)
    (hn : |t-T| ≤ 1 ∨ |t-2*T| ≤ 1)
    (hg : ∀ x, hsig x → ‖logDeriv riemannZeta (pt x t)‖ ≤ C*(2+|t|)^2) :
    ‖horizontalInt y T t‖ ≤ 144*C*rightC y*wC := by
  unfold horizontalInt
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x hx => by
      rw [Set.uIoc_of_le (by norm_num : (-(1/4):ℝ)≤5/4)] at hx
      exact horizontal_pt hy hb ht ⟨hx.1.le,hx.2⟩ hC hn (hg x ⟨hx.1.le,hx.2⟩))).trans ?_
  rw [show |(5/4:ℝ)-(-(1/4))| = 3/2 by norm_num]
  nlinarith [show 0 ≤ C*rightC y*wC by unfold wC; positivity [rc_nn hy]]

end GramEdges
end

noncomputable section
namespace GramLeft
open GramBase39 GramEdges Complex Filter
open scoped Topology

variable {y t : ℝ} {z : ℂ}

def shiftFactor (y : ℝ) (z : ℂ) := exp ((z-1/2)*(Real.log y:ℂ))

lemma gamma_ne (hz : 0 < z.im) : Gamma (z/2) ≠ 0 ∧ Gamma ((1-z)/2) ≠ 0 := by
  constructor
  · apply gamma_nz_off_real
    rw [show (z/2).im=z.im/2 by simp]
    positivity
  apply gamma_nz_off_real
  rw [show ((1-z)/2).im= -z.im/2 by simp]
  exact div_ne_zero (neg_ne_zero.mpr hz.ne') (by norm_num)

lemma mult_ne (hz : 0 < z.im) (y : ℝ) : multiplier y z ≠ 0 :=
  mul_ne_zero (div_ne_zero (gamma_ne hz).1 (gamma_ne hz).2) (exp_ne_zero _)

lemma gamma_ratio_pi (hy : 0 < y) (_hz : 0 < z.im) :
    Gammaℝ z / Gammaℝ (1-z) = multiplier y z * shiftFactor y z := by
  have hp : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : (Real.pi:ℂ)^(-z/2)/(Real.pi:ℂ)^(-(1-z)/2) =
      exp ((1/2-z)*(Real.log (Real.pi*y):ℂ))*shiftFactor y z := by
    rw [cpow_def_of_ne_zero hp,cpow_def_of_ne_zero hp,← exp_sub,shiftFactor,← exp_add,
      Real.log_mul Real.pi_ne_zero hy.ne',ofReal_add,ofReal_log Real.pi_pos.le,
      ofReal_log hy.le]
    congr 1
    ring
  rw [Gammaℝ_def,Gammaℝ_def,multiplier]
  calc
    _ = Gamma (z/2)/Gamma ((1-z)/2)*((Real.pi:ℂ)^(-z/2)/(Real.pi:ℂ)^(-(1-z)/2)) := by ring
    _ = _ := by rw [he];ring

lemma reflected (hy : 0 < y) (hz : 0 < z.im) :
    riemannZeta (1-z) = riemannZeta z * multiplier y z * shiftFactor y z := by
  have h₀ : z ≠ 0 := by rintro rfl;norm_num at hz
  have h₁ : 1-z ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he] at hz
    norm_num at hz
  have hΓ : Gammaℝ z ≠ 0 := by
    rw [Gammaℝ_def]
    exact mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (gamma_ne hz).1
  rw [riemannZeta_def_of_ne_zero h₁,riemannZeta_def_of_ne_zero h₀,completedRiemannZeta_one_sub,
    mul_assoc,← gamma_ratio_pi hy hz,div_mul_div_cancel₀ hΓ]

lemma refl_point (t : ℝ) : 1-pt line t = pt sig (-t) := by
  unfold pt line sig
  push_cast
  ring

lemma shift_der (y : ℝ) (z : ℂ) :
    HasDerivAt (shiftFactor y) (shiftFactor y z*(Real.log y:ℂ)) z := by
  simpa only [one_mul,shiftFactor] using!
    (((hasDerivAt_id' z).sub_const (1/2:ℂ)).mul_const (Real.log y:ℂ)).cexp

lemma reflect_chain {f g h : ℂ → ℂ} {z L : ℂ}
    (he : f ∘ (fun w : ℂ => 1-w) =ᶠ[𝓝 z] f * g * h)
    (hne : f z * g z ≠ 0) (hQ : h z ≠ 0)
    (hd : DifferentiableAt ℂ f z) (hdm : DifferentiableAt ℂ g z)
    (hds : DifferentiableAt ℂ f (1-z)) (hshift : HasDerivAt h (h z * L) z) :
    (-logDeriv f z) * g z = (logDeriv f (1-z)+L)*g z + deriv g z := by
  have hf := (logDeriv_congr_nhds he).eq_of_nhds
  have hd₁ : HasDerivAt (fun w : ℂ => 1-w) (-1) z := (hasDerivAt_id z).const_sub 1
  have hQd : logDeriv h z = L := by
    rw [logDeriv_apply,hshift.deriv,mul_div_cancel_left₀ _ hQ]
  have hg := right_ne_zero_of_mul hne
  rw [logDeriv_comp (f:=f) (x:=z) (g:=fun w : ℂ => 1-w) hds hd₁.differentiableAt,
    hd₁.deriv,logDeriv_mul (f:=f * g) (g:=h) z hne hQ (hd.mul hdm) hshift.differentiableAt,
    logDeriv_mul (f:=f) (g:=g) z (left_ne_zero_of_mul hne) hg hd hdm,hQd] at hf
  have hm : logDeriv g z * g z = deriv g z := div_mul_cancel₀ _ hg
  linear_combination g z * hf + hm

lemma refl_log (hy : 0 < y) (ht : 0 < t) :
    (-logDeriv riemannZeta (pt line t))*multiplier y (pt line t) =
      (logDeriv riemannZeta (pt sig (-t))+(Real.log y:ℂ))*multiplier y (pt line t) +
      deriv (multiplier y) (pt line t) := by
  let z := pt line t
  have hz : 0 < z.im := by rw [show z=pt line t by rfl,pt_im];exact ht
  have he : riemannZeta ∘ (fun w : ℂ => 1-w) =ᶠ[𝓝 z] riemannZeta * multiplier y * shiftFactor y := by
    filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    exact reflected hy hw
  have h' : riemannZeta (1-z) ≠ 0 := by
    show riemannZeta (1-pt line t) ≠ 0
    rw [refl_point]
    exact (right_Zeta_an _).2
  have hne : riemannZeta z * multiplier y z ≠ 0 := left_ne_zero_of_mul
    (show riemannZeta z * multiplier y z * shiftFactor y z ≠ 0 by rw [← reflected hy hz];exact h')
  have hd : DifferentiableAt ℂ riemannZeta z :=
    differentiableAt_riemannZeta (by intro h;rw [h] at hz;norm_num at hz)
  have hdm := (multiplier_an hz y).differentiableAt
  have hds : DifferentiableAt ℂ riemannZeta (1-z) := by
    show DifferentiableAt ℂ riemannZeta (1-pt line t)
    rw [refl_point];exact (right_Zeta_an _).1.differentiableAt
  rw [← refl_point t]
  exact reflect_chain he hne (exp_ne_zero _) hd hdm hds (shift_der y z)

end GramLeft
end

noncomputable section
namespace GramLeft
open GramBase39 GramEdges Complex Filter MeasureTheory
open scoped Topology

variable {y T t l r : ℝ} {z : ℂ}

def dW (T : ℝ) (z : ℂ) :=
  4*sin (swArg T z)^3 * (cos (swArg T z)*((Real.pi:ℂ) / ((T:ℂ)*I)))

lemma dW_eq (T : ℝ) (z : ℂ) : HasDerivAt (sinWin T) (dW T z) z := by
  have ha : HasDerivAt (swArg T) ((Real.pi:ℂ) / ((T:ℂ)*I)) z := by
    simpa only [swArg,mul_one_div] using!
      (((((hasDerivAt_id' z).sub_const (1/2:ℂ)).div_const ((T:ℂ)*I)).sub_const 1).const_mul
        (Real.pi:ℂ))
  simpa only [Nat.cast_ofNat,show (4:ℕ)-1=3 from rfl,dW,sinWin] using! (ha.csin.fun_pow 4)

lemma sin_three (u : ℝ) {d : ℂ} (hd : ‖d‖ ≤ 1) : ‖sin ((u:ℂ)+d)‖ ≤ 3 := by
  have hh : ‖sin (u:ℂ)‖ ≤ 1 := by
    rw [← ofReal_sin,Complex.norm_real,Real.norm_eq_abs]
    exact Real.abs_sin_le_one u
  linarith only [hd,hh,waveL u hd,norm_le_norm_sub_add (sin ((u:ℂ)+d)) (sin (u:ℂ))]

lemma dW_bd (b : Win y T) (t : ℝ) : ‖dW T (pt line t)‖ ≤ 324*Real.pi/T := by
  let u := Real.pi*(t/T-1)
  let d := I*(Real.pi*(1/2-line)/T:ℝ)
  have hd : ‖d‖ ≤ 1 := by
    unfold d line
    rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity [b.tp])]
    exact (div_le_one b.tp).mpr (by linarith [b.ht,Real.pi_le_four])
  have hc : ‖cos ((u:ℂ)+d)‖ ≤ 3 := by
    rw [← Complex.sin_add_pi_div_two,show (u:ℂ)+d+↑Real.pi/2=↑(u+Real.pi/2)+d by
      push_cast;ring]
    exact sin_three _ hd
  rw [dW,swArg_eq b.tp,norm_mul,norm_mul,norm_ofNat,norm_pow,norm_mul,norm_div,norm_mul,
    norm_I,mul_one,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos b.tp,abs_of_pos Real.pi_pos]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (sin_three u hd) 3) (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_right hc (by positivity [b.tp])) (by positivity [b.tp])
    (by norm_num)).trans_eq (by ring)

lemma left_line : hsig line := by constructor <;> norm_num [line]

lemma mulleft_bd (b : Win y T) (ht : htime T t) :
    ‖multiplier y (pt line t)‖ ≤ 3*rcPow y T :=
  (multiplier_bd b.yp b ht left_line).trans
    (mul_le_mul_of_nonneg_left (amp_gen b.yp b ht left_line) (by norm_num))

lemma windowed_bd (b : Win y T) (ht : htime T t) :
    ‖CW y T (pt line t)‖ ≤ 24*rcPow y T := by
  have hw := win_bd (T:=T) (t:=t) (by linarith [b.ht]) (broad left_line)
  rw [CW,norm_mul]
  exact (mul_le_mul (mulleft_bd b ht) hw (norm_nonneg _) (by positivity [rcPow_nn b.yp b])).trans_eq
    (by ring)

def dCW (y T t : ℝ) := deriv (CW y T) (pt line t)
def loss (y T t : ℝ) := multiplier y (pt line t)*dW T (pt line t)
def aTerm (y t : ℝ) := logDeriv riemannZeta (pt sig (-t))+(Real.log y:ℂ)
def kTerm (y T t : ℝ) := aTerm y t*CW y T (pt line t)
def kInt (y T l r : ℝ) := ∫ t in l..r, kTerm y T t

lemma left_split (hy : 0 < y) (ht : 0 < t) (T : ℝ) :
    integrand y T (pt line t) = kTerm y T t + dCW y T t - loss y T t := by
  have hz : 0 < (pt line t).im := by rwa [pt_im]
  have he : dCW y T t = deriv (multiplier y) (pt line t)*sinWin T (pt line t) +
      multiplier y (pt line t)*dW T (pt line t) :=
    (((multiplier_an hz y).differentiableAt.hasDerivAt).mul (dW_eq T _)).deriv
  rw [integrand,kTerm,he,loss,CW,← mul_assoc,refl_log hy ht,aTerm]
  ring

lemma dCW_cont (y T : ℝ) : ContinuousOn (dCW y T) (Set.Ioi 0) := by
  intro t ht
  have hz : 0 < (pt line t).im := by rw [pt_im];exact ht
  have hpt : ContinuousAt (pt line) t := by unfold pt; fun_prop
  exact ((CW_an y T hz).deriv.continuousAt.comp hpt).continuousWithinAt

lemma loss_cont (y T : ℝ) : ContinuousOn (loss y T) (Set.Ioi 0) := by
  intro t ht
  have hz : 0 < (pt line t).im := by rw [pt_im];exact ht
  have hpt : ContinuousAt (pt line) t := by unfold pt; fun_prop
  have hw : ContinuousAt (dW T) (pt line t) := by unfold dW swArg;fun_prop
  exact (((multiplier_an hz y).continuousAt.mul hw).comp hpt).continuousWithinAt

lemma aTerm_cont (y t : ℝ) : ContinuousAt (aTerm y) t := by
  obtain ⟨ha,hn⟩ := right_Zeta_an (-t)
  have hpt : ContinuousAt (fun s => pt sig (-s)) t := by unfold pt; fun_prop
  have hlog : ContinuousAt (logDeriv riemannZeta) (pt sig (-t)) := (ha.deriv.div ha hn).continuousAt
  have hh : ContinuousAt (fun s : ℝ => logDeriv riemannZeta (pt sig (-s))) t :=
    hlog.comp (f:=fun s : ℝ => pt sig (-s)) (x:=t) hpt
  exact hh.add continuousAt_const

lemma kTerm_cont (y T : ℝ) : ContinuousOn (kTerm y T) (Set.Ioi 0) := by
  intro t ht
  have hz : 0 < (pt line t).im := by rw [pt_im];exact ht
  have hpt : ContinuousAt (pt line) t := by unfold pt; fun_prop
  exact ((aTerm_cont y t).mul ((CW_an y T hz).continuousAt.comp hpt)).continuousWithinAt

lemma dCW_eq (y T : ℝ) (ht : 0 < t) :
    HasDerivAt (fun v : ℝ => CW y T (pt line v)) (dCW y T t*I) t := by
  have hz : 0 < (pt line t).im := by rwa [pt_im]
  have hp : HasDerivAt (fun v : ℂ => (line:ℂ)+v*I) I (t:ℂ) := by
    simpa only [one_mul] using! ((hasDerivAt_id' (t:ℂ)).mul_const I).const_add (line:ℂ)
  exact ((CW_an y T hz).differentiableAt.hasDerivAt.comp (t:ℂ) hp).comp_ofReal

end GramLeft
end

noncomputable section
namespace GramLeft
open GramBase39 GramEdges Complex Filter MeasureTheory
open scoped Topology

variable {y T t l r : ℝ}

lemma dCW_int (b : Win y T)
    (hl : l ∈ Set.Icc (T-1) T) (hr : r ∈ Set.Icc (2*T) (2*T+1)) :
    ‖∫ t in l..r, dCW y T t‖ ≤ 48*rcPow y T := by
  have hp : 0 < l := by linarith [hl.1,b.ht]
  have hlt : l ≤ r := by linarith [hl.2,hr.1,b.ht]
  have hi := integrable_of_cts_pos (dCW_cont y T) hp hlt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun v : ℝ => CW y T (pt line v))
    (fun t ht => by rw [Set.uIcc_of_le hlt] at ht; exact dCW_eq y T (hp.trans_le ht.1)) (hi.mul_const I)
  rw [intervalIntegral.integral_mul_const] at he
  rw [← mul_one ‖_‖,← norm_I,← norm_mul,he]
  exact (norm_sub_le _ _).trans ((add_le_add
    (windowed_bd b ⟨by linarith [hr.1,b.ht],hr.2⟩)
    (windowed_bd b ⟨hl.1,by linarith [hl.2,b.ht]⟩)).trans_eq (by ring))

lemma loss_int (b : Win y T)
    (hl : l ∈ Set.Icc (T-1) T) (hr : r ∈ Set.Icc (2*T) (2*T+1)) :
    ‖∫ t in l..r, loss y T t‖ ≤ 1944*Real.pi*rcPow y T := by
  have hlt : l ≤ r := by linarith [hl.2,hr.1,b.ht]
  have hp := b.tp
  have hh := rcPow_nn b.yp b
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=3*rcPow y T*(324*Real.pi/T)) (fun t ht => by
      rw [Set.uIoc_of_le hlt] at ht
      rw [loss,norm_mul]
      exact mul_le_mul (mulleft_bd b ⟨hl.1.trans ht.1.le,ht.2.trans hr.2⟩)
        (dW_bd b t) (norm_nonneg _) (by positivity))).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hlt)]
  exact (mul_le_mul_of_nonneg_left (by linarith [hr.2,hl.1,b.ht] : r-l ≤ 2*T)
    (by positivity : 0 ≤ 3*rcPow y T*(324*Real.pi/T))).trans_eq (by field_simp;ring)

lemma vert_split_bd (b : Win y T)
    (hl : l ∈ Set.Icc (T-1) T) (hr : r ∈ Set.Icc (2*T) (2*T+1)) :
    ‖verticalInt y T line l r‖ ≤ ‖kInt y T l r‖ + (48+1944*Real.pi)*rcPow y T := by
  have hlt : l ≤ r := by linarith [hl.2,hr.1,b.ht]
  have hp : 0 < l := by linarith [hl.1,b.ht]
  have h₁ := integrable_of_cts_pos (kTerm_cont y T) hp hlt
  have h₂ := integrable_of_cts_pos (dCW_cont y T) hp hlt
  have h₃ := integrable_of_cts_pos (loss_cont y T) hp hlt
  have he : verticalInt y T line l r = kInt y T l r + (∫ t in l..r, dCW y T t) -
      (∫ t in l..r, loss y T t) := by
    rw [verticalInt,kInt,← intervalIntegral.integral_add h₁ h₂,
      ← intervalIntegral.integral_sub (h₁.add h₂) h₃]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hlt] at ht
    exact left_split b.yp (hp.trans_le ht.1) T
  rw [he]
  linarith only [norm_sub_le (kInt y T l r + (∫ t in l..r, dCW y T t)) (∫ t in l..r, loss y T t),
    norm_add_le (kInt y T l r) (∫ t in l..r, dCW y T t),dCW_int b hl hr,loss_int b hl hr]

end GramLeft
end

noncomputable section
namespace GramLeft
open GramBase39 GramEdges Complex MeasureTheory Filter
open scoped Topology

variable {y T t l r : ℝ}

def aC (y : ℝ) := Ccoeff + Real.log y
lemma aC_nn (b : Win y T) : 0 ≤ aC y := add_nonneg Ccoeff_nn b.ly0
lemma aTerm_bd (b : Win y T) (t : ℝ) : ‖aTerm y t‖ ≤ aC y := by
  rw [aTerm,aC]
  apply (norm_add_le _ _).trans
  rw [norm_real,Real.norm_eq_abs,abs_of_nonneg b.ly0]
  exact add_le_add (rightLog_bound _) le_rfl

lemma k_point_bd (_hy : 0 < y) (hb : Win y T) (ht : htime T t) :
    ‖kTerm y T t‖ ≤ 24*aC y*rcPow y T := by
  rw [kTerm,norm_mul]
  exact (mul_le_mul (aTerm_bd hb _) (windowed_bd hb ht) (norm_nonneg _)
    (aC_nn hb)).trans_eq (by ring)

def kModel (y T t : ℝ) := aTerm y t*model line y t*(w (t/T):ℂ)
def kErr (y T t : ℝ) := kTerm y T t-kModel y T t

lemma k_err_pt (hy : 0 < y) (hb : htBig y T) (ht : htime T t) :
    ‖kErr y T t‖ ≤ aC y*reC*rcPow y T/T := by
  have hx : hsig line := by constructor <;> norm_num [line]
  have h := model_err (htime_96 hb ht) hy (broad hx)
  have ha := amp_gen hy hb ht hx
  have hw := win_bd (T:=T) (t:=t) (by linarith [hb.ht]) (broad hx)
  have hn := win_err (T:=T) (t:=t) (by linarith [hb.ht]) (broad hx)
  let z := pt line t
  have he : kErr y T t = (aTerm y t)*(
        (multiplier y z-model line y t)*sinWin T z +
        model line y t*(sinWin T z-(w (t/T):ℂ))) := by
    unfold kErr kTerm CW kModel z; ring
  have hbase := rcPow_nn hy hb
  have hmp : ‖multiplier y z-model line y t‖ ≤ rcPow y T*(384/T) :=
    h.trans (mul_le_mul ha (recip_time hb ht) (by positivity [htime_pos hb ht]) hbase)
  have hadd : ‖(multiplier y z-model line y t)*sinWin T z +
        model line y t*(sinWin T z-(w (t/T):ℂ))‖ ≤
        (rcPow y T*(384/T))*8+rcPow y T*(160*Real.pi/T) := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,model_norm hy (htime_pos hb ht)]
    exact add_le_add
      (mul_le_mul hmp hw (norm_nonneg _) (by positivity [ht_pos hb]))
      (mul_le_mul ha hn (norm_nonneg _) hbase)
  rw [he,norm_mul]
  refine (mul_le_mul (aTerm_bd hb _) hadd (norm_nonneg _) (aC_nn hb)).trans (le_of_eq ?_)
  unfold reC
  ring

lemma base_cts {y : ℝ} (hy : 0 < y) (T : ℝ) :
    ContinuousOn (fun t => model line y t*(w (t/T):ℂ)) (Set.Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := ht
  have hd : (t/(2*Real.pi*y)) ≠ 0 := by positivity
  have hfrac : ContinuousAt (fun t : ℝ => t/(2*Real.pi*y)) t := by fun_prop
  have hlog : ContinuousAt (fun t : ℝ => Real.log (t/(2*Real.pi*y))) t :=
    (Real.continuousAt_log hd).comp (f:=fun v : ℝ => v/(2*Real.pi*y)) (x:=t) hfrac
  have hamp : ContinuousAt (modelAmp line y) t := by
    unfold modelAmp
    exact (continuousAt_id.div_const _).rpow_const (Or.inl hd)
  have harg : ContinuousAt (modelArg y) t := by
    unfold modelArg
    exact ((continuousAt_id.mul hlog).sub continuousAt_id).sub continuousAt_const
  have ho' : ContinuousAt osc (modelArg y t) := by unfold osc; fun_prop
  have hm : ContinuousAt (model line y) t :=
    ((Complex.continuous_ofReal.continuousAt.comp hamp)).mul (ho'.comp harg)
  have hw : ContinuousAt (fun t : ℝ => (w (t/T):ℂ)) t := by unfold w; fun_prop
  exact (hm.mul hw).continuousWithinAt

lemma k_model_cont {y : ℝ} (hy : 0 < y) (T : ℝ) :
    ContinuousOn (kModel y T) (Set.Ioi 0) := by
  have ha : ContinuousOn (aTerm y) (Set.Ioi 0) :=
    fun t _ => (aTerm_cont y t).continuousWithinAt
  unfold kModel
  simpa only [mul_assoc,Pi.mul_def] using! ha.mul (base_cts hy T)

lemma k_int_err (hy : 0 < y) (hb : htBig y T)
    (hl : l ∈ Set.Icc (T-1) T) (hr : r ∈ Set.Icc (2*T) (2*T+1)) :
    ‖kInt y T l r - ∫ t in T..2*T, kModel y T t‖ ≤ aC y*(48+reC)*rcPow y T := by
  have hT := ht_pos hb
  have hTl : T ≤ 2*T := by linarith
  have hlp : 0 < l := by linarith [hb.ht,hl.1]
  have hs₁ := integrable_of_cts_pos (kTerm_cont y T) hlp hl.2
  have hs₂ := integrable_of_cts_pos (kTerm_cont y T) hT hTl
  have hs₃ := integrable_of_cts_pos (kTerm_cont y T) (by linarith) hr.1
  have hs₄ := integrable_of_cts_pos (k_model_cont hy T) hT hTl
  have he : kInt y T l r - (∫ t in T..2*T, kModel y T t) =
       kInt y T l T + (∫ t in T..2*T, kErr y T t) + kInt y T (2*T) r := by
    have h₁ := intervalIntegral.integral_add_adjacent_intervals hs₁ hs₂
    have h₂ := intervalIntegral.integral_add_adjacent_intervals (hs₁.trans hs₂) hs₃
    simp only [kInt,kErr,intervalIntegral.integral_sub hs₂ hs₄]
    linear_combination -h₁-h₂
  have hb₁ : ‖kInt y T l T‖ ≤ 24*aC y*rcPow y T := by
    unfold kInt
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => by
        rw [Set.uIoc_of_le hl.2] at ht
        exact k_point_bd hy hb ⟨hl.1.trans ht.1.le,by linarith [ht.2]⟩)).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hl.2)]
    exact mul_le_of_le_one_right (by positivity [aC_nn hb,rcPow_nn hy hb]) (by linarith [hl.1])
  have hb₂ : ‖kInt y T (2*T) r‖ ≤ 24*aC y*rcPow y T := by
    unfold kInt
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => by
        rw [Set.uIoc_of_le hr.1] at ht
        exact k_point_bd hy hb ⟨by linarith [ht.1],ht.2.trans hr.2⟩)).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
    exact mul_le_of_le_one_right (by positivity [aC_nn hb,rcPow_nn hy hb]) (by linarith [hr.2])
  have hb₃ : ‖∫ t in T..2*T, kErr y T t‖ ≤ aC y*reC*rcPow y T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => by
        rw [Set.uIoc_of_le hTl] at ht
        exact k_err_pt hy hb ⟨by linarith [ht.1],by linarith [ht.2]⟩)).trans ?_
    rw [show 2*T-T=T by ring,abs_of_pos hT,div_mul_cancel₀ _ hT.ne']
  rw [he]
  linarith [norm_add_le (kInt y T l T+(∫ t in T..2*T, kErr y T t)) (kInt y T (2*T) r),
    norm_add_le (kInt y T l T) (∫ t in T..2*T, kErr y T t)]

lemma k_decomp (y T t : ℝ) : kModel y T t = (Real.log y:ℂ) * rawTerm y T 1 t - leftTerm y T t := by
  rw [kModel,rawTerm,leftTerm,aTerm,waveProd]
  simp only [Nat.cast_one,Real.log_one,mul_zero,show osc 0=1 by simp [osc]]
  ring

lemma k_model_bd (b : Win y T) :
    ‖∫ t in T..2*T, kModel y T t‖ ≤
      Real.log y*(fac y T*outsideC) + ‖∫ t in T..2*T, leftTerm y T t‖ := by
  have hT := b.tp
  have hlt : T ≤ 2*T := by linarith
  have hraw : IntervalIntegrable (rawTerm y T 1) volume T (2*T) := by
    unfold rawTerm
    simp only [waveProd,Nat.cast_one,Real.log_one,mul_zero,show osc 0=1 by simp [osc],mul_one]
    exact integrable_of_cts_pos (base_cts b.yp T) hT hlt
  have h₀ := hraw.const_mul (Real.log y:ℂ)
  have hm := integrable_of_cts_pos (k_model_cont b.yp T) hT hlt
  have h₁ : IntervalIntegrable (leftTerm y T) volume T (2*T) := by
    rw [show leftTerm y T = (fun t => (Real.log y:ℂ)*rawTerm y T 1 t - kModel y T t) by
      funext t;rw [k_decomp];ring]
    exact h₀.sub hm
  simp only [k_decomp]
  rw [intervalIntegral.integral_sub h₀ h₁,intervalIntegral.integral_const_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg b.ly0]
  exact add_le_add (mul_le_mul_of_nonneg_left (left_zero_bd b) b.ly0) le_rfl

end GramLeft
end
