import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory Finset Filter FourierTransform
open scoped Topology Real
noncomputable section

private def phaseR (r : ℤ) (t : ℝ) := Complex.exp (-Complex.I * ((2 * Real.pi * (r : ℝ) * t : ℝ) : ℂ))
private def freqR (r : ℤ) := -Complex.I * ((2 * Real.pi * (r : ℝ) : ℝ) : ℂ)
private lemma phaseR_norm (r t) : ‖phaseR r t‖ = 1 := by simp [phaseR,Complex.norm_exp]

private lemma ibpR (r : ℤ) (u v : ℝ) (f g : ℝ → ℝ)
    (df : ∀ x,HasDerivAt f (g x) x) (cg : Continuous g) :
    (∫ x in u..v, (f x:ℂ)*phaseR r x)*freqR r =
      (f v:ℂ)*phaseR r v-(f u:ℂ)*phaseR r u-(∫ x in u..v, (g x:ℂ)*phaseR r x) := by
  have dp (x : ℝ) : HasDerivAt (phaseR r) (phaseR r x*freqR r) x := by
    have h := (((hasDerivAt_id' x).const_mul (2*Real.pi*(r:ℝ))).ofReal_comp.const_mul
      (-Complex.I)).cexp
    simpa only [phaseR,freqR,mul_one] using! h
  have cp : Continuous (phaseR r) := continuous_iff_continuousAt.mpr fun x => (dp x).continuousAt
  rw [← intervalIntegral.integral_mul_const]
  simp_rw [mul_assoc]
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=fun x => (f x:ℂ)) (v:=phaseR r) (fun x _ => (df x).ofReal_comp)
    (fun x _ => dp x) (Complex.continuous_ofReal.comp cg |>.intervalIntegrable _ _)
    ((cp.mul continuous_const).intervalIntegrable _ _)

private def hR (d t : ℝ) := (Real.cos (π*t)+Real.cos (π*d))^2/4
private def h1R (d t : ℝ) := -(π/2)*(Real.cos (π*t)+Real.cos (π*d))*Real.sin (π*t)
private def h2R (d t : ℝ) := π^2/2*(Real.sin (π*t)^2-(Real.cos (π*t)+Real.cos (π*d))*Real.cos (π*t))
private def h3R (d t : ℝ) := π^3/2*Real.sin (π*t)*(4*Real.cos (π*t)+Real.cos (π*d))

private lemma dhR (d x : ℝ) : HasDerivAt (hR d) (h1R d x) x := by
  unfold hR h1R
  convert (((((hasDerivAt_id' x).const_mul π).cos.add_const (Real.cos (π*d))).pow 2).div_const 4) using 1
  ring
private lemma dh1R (d x : ℝ) : HasDerivAt (h1R d) (h2R d x) x := by
  unfold h1R h2R
  have e := (hasDerivAt_id' x).const_mul π
  convert (((e.cos.add_const (Real.cos (π*d))).const_mul (-(π/2))).mul e.sin) using 1
  ring
private lemma dh2R (d x : ℝ) : HasDerivAt (h2R d) (h3R d x) x := by
  unfold h2R h3R
  have e := (hasDerivAt_id' x).const_mul π
  convert (((e.sin.pow 2).sub ((e.cos.add_const (Real.cos (π*d))).mul e.cos)).const_mul (π^2/2)) using 1
  ring

private def gR (t : ℝ) := if |t| ≤ 1 then (Real.cos (π*t/2))^2 else 0
private def fR (d t : ℝ) : ℂ := ↑(gR (t+d)*gR (t-d))
private def bR (r : ℤ) (d : ℝ) := ∫ t : ℝ, fR d t * phaseR r t

private lemma fR_on (d t : ℝ) (ht : |t| ≤ 1-|d|) : fR d t = (hR d t:ℂ) := by
  have u : |t+d| ≤ 1 := (abs_add_le _ _).trans (by linarith)
  have v : |t-d| ≤ 1 := (abs_sub _ _).trans (by linarith)
  unfold fR gR hR
  rw [if_pos u,if_pos v,Real.cos_add_cos,← mul_add,← mul_sub]
  congr 1
  ring

private lemma fR_off (d t : ℝ) (ht : ¬ |t| ≤ 1-|d|) : fR d t = 0 := by
  unfold fR gR
  split_ifs with a b
  · rw [abs_le] at a b
    exfalso
    apply ht
    rw [abs_le]
    rcases le_total 0 d with h|h
    · rw [abs_of_nonneg h];constructor <;> linarith
    · rw [abs_of_nonpos h];constructor <;> linarith
  all_goals simp

private lemma bR_int (r : ℤ) (d : ℝ) (hd : |d| ≤ 1) :
    bR r d = ∫ t in -(1-|d|)..(1-|d|), (hR d t:ℂ)*phaseR r t := by
  let a := 1-|d|
  have ab : -a ≤ a := by unfold a;linarith
  rw [intervalIntegral.integral_of_le ab,setIntegral_congr_set Ioc_ae_eq_Icc]
  unfold bR
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Icc (-a) a)
    (fun x hx => by rw [fR_off d x (fun h => hx (abs_le.mp h)),zero_mul])]
  exact setIntegral_congr_fun measurableSet_Icc (fun x hx => by rw [fR_on d x (abs_le.mpr hx)])

private lemma endR (d : ℝ) : hR d (1-|d|) = 0 ∧ hR d (-(1-|d|)) = 0 ∧
    h1R d (1-|d|) = 0 ∧ h1R d (-(1-|d|)) = 0 := by
  have e : Real.cos (π*(1-|d|)) = -Real.cos (π*d) := by
    rw [mul_sub,mul_one,Real.cos_pi_sub]
    rcases le_total 0 d with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,mul_neg,Real.cos_neg]
  simp only [hR,h1R,mul_neg,Real.cos_neg,e,neg_add_cancel];norm_num

private lemma decayR : ∃ C : ℝ, 0 < C ∧ ∀ (r : ℤ) (d : ℝ), |d| ≤ 1 →
    ‖bR r d‖ ≤ C/(1+|(r:ℝ)|)^3 := by
  let U := Set.Icc (-1:ℝ) 1
  let F (p : ℝ × ℝ) := |hR p.1 p.2| + |h2R p.1 p.2| + |h3R p.1 p.2|
  have cf : Continuous F := by unfold F hR h2R h3R;fun_prop
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (U ×ˢ U)).exists_bound_of_continuousOn cf.continuousOn
  let B := |A|+1
  have bp : 0 < B := by unfold B;positivity
  refine ⟨4*B,by positivity,?_⟩
  intro r d hd
  let a := 1-|d|
  have ap : 0 ≤ a := sub_nonneg.mpr hd
  have au : a ≤ 1 := sub_le_self _ (abs_nonneg _)
  have M (t : ℝ) (ht : t ∈ Set.Icc (-a) a) :
      |hR d t| ≤ B ∧ |h2R d t| ≤ B ∧ |h3R d t| ≤ B := by
    have h := hA (d,t) ⟨abs_le.mp hd,by exact ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
    rw [Real.norm_eq_abs] at h
    have hh := (le_abs_self _).trans (h.trans (le_abs_self A))
    change |hR d t| + |h2R d t| + |h3R d t| ≤ |A| at hh
    unfold B
    have p := abs_nonneg (hR d t)
    have q := abs_nonneg (h2R d t)
    have s := abs_nonneg (h3R d t)
    constructor;linarith
    constructor <;> linarith
  let J (f : ℝ → ℝ) := ∫ t in -a..a,(f t:ℂ)*phaseR r t
  have small (f : ℝ → ℝ) (h : ∀ t ∈ Set.Icc (-a) a, |f t| ≤ B) : ‖J f‖ ≤ 2*B := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=B) ?_).trans ?_
    · intro t ht
      rw [Set.uIoc_of_le (by linarith : -a ≤ a)] at ht
      rw [norm_mul,phaseR_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact h t ⟨ht.1.le,ht.2⟩
    · rw [abs_of_nonneg (by linarith : 0 ≤ a - -a)]
      nlinarith
  have eq : bR r d = J (hR d) := bR_int r d hd
  rw [eq,le_div_iff₀ (by positivity)]
  by_cases z : r = 0
  · have hh := small (hR d) (fun t ht => (M t ht).1)
    simp only [z,Int.cast_zero,abs_zero,add_zero,one_pow,mul_one]
    linarith
  have e := endR d
  have i0 := ibpR r (-a) a _ _ (dhR d) (by unfold h1R;fun_prop)
  have i1 := ibpR r (-a) a _ _ (dh1R d) (by unfold h2R;fun_prop)
  have i2 := ibpR r (-a) a _ _ (dh2R d) (by unfold h3R;fun_prop)
  have E : J (hR d)*freqR r^3 =
      (h2R d a:ℂ)*phaseR r a-(h2R d (-a):ℂ)*phaseR r (-a)-J (h3R d) := by
    rw [show J (hR d)*freqR r^3 = J (hR d)*freqR r*freqR r*freqR r by ring]
    unfold J
    rw [i0,show hR d a = 0 from e.1,show hR d (-a) = 0 from e.2.1,
      Complex.ofReal_zero,zero_mul,zero_mul,sub_zero,zero_sub,neg_mul,i1,
      show h1R d a = 0 from e.2.2.1,show h1R d (-a) = 0 from e.2.2.2,
      Complex.ofReal_zero,zero_mul,zero_mul,sub_zero,zero_sub,neg_neg,i2]
  have fr : 1+|(r:ℝ)| ≤ ‖freqR r‖ := by
    have u : (1:ℝ) ≤ |(r:ℝ)| := by exact_mod_cast (show 1 ≤ |r| by have := abs_pos.mpr z;omega)
    simp only [freqR,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [Real.pi_gt_three]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) fr 3) (norm_nonneg _)).trans ?_
  rw [← norm_pow,← norm_mul,E]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (small (h3R d) (fun t ht => (M t ht).2.2))).trans ?_)
  simp only [norm_mul,phaseR_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  linarith only [(M a ⟨by linarith,le_rfl⟩).2.1,(M (-a) ⟨le_rfl,by linarith⟩).2.1]

private lemma sumR (F : ℤ → ℂ) (C : ℝ)
    (h : ∀ r, ‖F r‖ ≤ C/(1+|(r:ℝ)|)^3) : Summable F := by
  have e : Summable (fun n : ℕ => C/(1+(n:ℝ))^3) := by
    have l := ((Real.summable_one_div_nat_add_rpow 1 (3:ℕ)).mpr (by norm_num)).mul_left C
    have k (n : ℕ) : |(n:ℝ)+1| = n+1 := abs_of_pos (by positivity)
    simpa only [Real.rpow_natCast,k,mul_one_div,add_comm (1:ℝ)] using l
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact .of_norm_bounded e (fun n => by simpa using h n)
  · exact .of_norm_bounded e (fun n => by simpa using h (-n))

private lemma tailR (F : ℤ → ℂ) (C : ℝ) (cp : 0 < C)
    (h : ∀ r, ‖F r‖ ≤ C/(1+|(r:ℝ)|)^3) (R : ℕ) :
    ‖(∑' r, F r) - ∑ r ∈ Icc (-(R:ℤ)) (R:ℤ), F r‖ ≤ 2*C/(1+(R:ℝ))^2 := by
  let I (n : ℕ) := Icc (-(n:ℤ)) (n:ℤ)
  let S (n : ℕ) := ∑ r ∈ I n,F r
  let A (n : ℕ) := 2*C/(1+(n:ℝ))^2
  have step (n : ℕ) : ‖S (n+1)-S n‖ + A (n+1) ≤ A n := by
    have ii : I (n+1) = insert (-((n:ℤ)+1)) (insert ((n:ℤ)+1) (I n)) := by
      ext k
      simp only [I,mem_Icc,mem_insert,Nat.cast_add,Nat.cast_one]
      omega
    have si : S (n+1)-S n = F (-((n:ℤ)+1))+F ((n:ℤ)+1) := by
      unfold S
      rw [ii,sum_insert (by simp [I];omega),sum_insert (by simp [I]),← add_assoc,add_sub_cancel_right]
    rw [si]
    refine (add_le_add_left ((norm_add_le _ _).trans (add_le_add (h _) (h _))) _).trans ?_
    unfold A
    push_cast
    rw [abs_neg,abs_of_pos (show (0:ℝ) < n+1 by positivity)]
    field_simp
    nlinarith [sq_nonneg (n:ℝ)]
  have ti : Tendsto I atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · intro m n hmn k hk
      simp only [I,mem_Icc] at *
      omega
    · intro k
      exact ⟨k.natAbs,by simp only [I,mem_Icc];omega⟩
  have ts : Tendsto S atTop (𝓝 (∑' r,F r)) := (sumR F C h).hasSum.comp ti
  apply le_of_tendsto (ts.sub_const (S R)).norm
  filter_upwards [eventually_ge_atTop R] with n hn
  have ub : ‖S n-S R‖ + A n ≤ A R := by
    induction n,hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have e := norm_sub_le_norm_sub_add_norm_sub (S (n+1)) (S n) (S R)
      linarith only [e,ih,step n]
  exact le_trans (le_add_of_nonneg_right (by unfold A;positivity : 0 ≤ A n)) ub

private lemma gR_cont : Continuous gR := by
  apply continuous_if_le (continuous_id.abs) continuous_const
    (by fun_prop) continuousOn_const
  intro t ht
  change |t| = 1 at ht
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ht with rfl|rfl <;>
    simp [Real.cos_pi_div_two,neg_div]

private lemma poissonR (d u : ℝ) (hd : |d| ≤ 1) :
    ((∑ j ∈ Icc (⌊u⌋-3) (⌊u⌋+3), gR (u+d-(j:ℝ))*gR (u-d-(j:ℝ)) : ℝ):ℂ) =
    ∑' r : ℤ, bR r d * Complex.exp (Complex.I * ((2*π*(r:ℝ)*u:ℝ):ℂ)) := by
  have cf : Continuous (fR d) :=
    Complex.continuous_ofReal.comp ((gR_cont.comp (continuous_id.add continuous_const)).mul
      (gR_cont.comp (continuous_id.sub continuous_const)))
  have ft (r : ℤ) : 𝓕 (fR d) r = bR r d := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    unfold bR phaseR
    apply integral_congr_ae
    filter_upwards with t
    rw [smul_eq_mul,mul_comm _ (fR d t)]
    push_cast
    ring_nf
  have big : Asymptotics.IsBigO (cocompact ℝ) (fR d) (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [(isCompact_Icc : IsCompact (Set.Icc (-1:ℝ) 1)).compl_mem_cocompact] with t ht
    have e : ¬ |t| ≤ 1-|d| := fun h => ht (abs_le.mp (h.trans (sub_le_self _ (abs_nonneg _))))
    rw [fR_off _ _ e,norm_zero,one_mul]
    exact norm_nonneg _
  obtain ⟨C,hC,b⟩ := decayR
  have sf : Summable (fun r : ℤ => 𝓕 (fR d) r) := by
    simp_rw [ft]
    exact sumR _ C (fun r => b r d hd)
  have ps := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable cf (by norm_num : (1:ℝ)<2) big sf u
  have char (r : ℤ) : fourier r (u : UnitAddCircle) = Complex.exp (Complex.I * ((2*π*(r:ℝ)*u:ℝ):ℂ)) := by
    rw [fourier_coe_apply]
    push_cast
    ring_nf
  simp_rw [ft,char] at ps
  rw [← ps,← (Equiv.neg ℤ).tsum_eq (fun j : ℤ => fR d (u+j))]
  simp only [Equiv.neg_apply,Int.cast_neg,← sub_eq_add_neg]
  rw [tsum_eq_sum (s:=Icc (⌊u⌋-3) (⌊u⌋+3))]
  · rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro j _
    unfold fR
    rw [show u-j+d = u+d-j by ring,show u-j-d = u-d-j by ring]
  · intro j hj
    apply fR_off
    intro hu
    apply hj
    have he := abs_le.mp (hu.trans (sub_le_self _ (abs_nonneg _)))
    have lo := Int.floor_le u
    have hi := Int.lt_floor_add_one u
    apply mem_Icc.mpr
    constructor
    · exact_mod_cast (show (⌊u⌋:ℝ)-3 ≤ (j:ℝ) by linarith)
    · exact_mod_cast (show (j:ℝ) ≤ (⌊u⌋:ℝ)+3 by linarith)

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.R093 : (∃ C : ℝ, 0 < C ∧
  let g : ℝ → ℝ := fun t => if |t| ≤ 1 then (Real.cos (Real.pi * t / 2)) ^ 2 else 0
  let b : ℤ → ℝ → ℂ := fun r d =>
    ∫ t : ℝ, ((g (t + d) * g (t - d) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((2 * Real.pi * (r : ℝ) * t : ℝ) : ℂ))
  (∀ (r : ℤ) (d : ℝ), |d| ≤ 1 → ‖b r d‖ ≤ C / ((1 + |(r : ℝ)|) ^ 3)) ∧
  (∀ (d u : ℝ) (T : ℝ), |d| ≤ 1 → 10 ≤ T →
    let R : ℕ := ⌈Real.sqrt (Real.log T)⌉₊
    ‖(((∑ j ∈ Finset.Icc (⌊u⌋ - 3) (⌊u⌋ + 3), g (u + d - (j : ℝ)) * g (u - d - (j : ℝ))) : ℝ) : ℂ)
      - (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          b r d * Complex.exp (Complex.I * ((2 * Real.pi * (r : ℝ) * u : ℝ) : ℂ)))‖
      ≤ C / Real.log T)) := by
  obtain ⟨C,hC,h⟩ := decayR
  refine ⟨2*C,by positivity,?_⟩
  intro g b
  constructor
  · intro r d hd
    exact (h r d hd).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  intro d u T hd ht R
  let F (r : ℤ) := bR r d * Complex.exp (Complex.I * ((2*π*(r:ℝ)*u:ℝ):ℂ))
  have bound (r) : ‖F r‖ ≤ C/(1+|(r:ℝ)|)^3 := by
    unfold F
    rw [norm_mul,Complex.norm_exp_I_mul_ofReal,mul_one]
    exact h r d hd
  change ‖((∑ j ∈ Icc (⌊u⌋-3) (⌊u⌋+3), gR (u+d-(j:ℝ))*gR (u-d-(j:ℝ)) : ℝ):ℂ) -
    ∑ r ∈ Icc (-(R:ℤ)) (R:ℤ), F r‖ ≤ _
  rw [poissonR d u hd]
  refine (tailR F C hC bound R).trans ?_
  have hp : 0 < Real.log T := Real.log_pos (by linarith)
  apply div_le_div_of_nonneg_left (by positivity) hp
  have uR : Real.sqrt (Real.log T) ≤ (R:ℝ) := Nat.le_ceil _
  nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg (Real.log T)]
