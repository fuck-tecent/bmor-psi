import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part008SecondDecay
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part003SwitchedDivisorRectangle
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part010PowerWindow

-- RSGaussian
section
open MeasureTheory Complex Filter Set
open scoped Topology
namespace YoungWu.Band.Split
noncomputable section

def gaussianTerm (j : ℕ) (a x t : ℝ) :=
  vertical a t ^ j * exp (2 * vertical a t ^ 2 + vertical a t * x)
def moment (j : ℕ) (a x : ℝ) := ∫ t : ℝ, gaussianTerm j a x t

def major (j : ℕ) (a : ℝ) :=
  (j.factorial:ℝ) * Real.exp (|a|+1+2*a^2)
theorem major_nonneg (j : ℕ) (a : ℝ) : 0 ≤ major j a := by unfold major;positivity

theorem gaussianTerm_bound (j : ℕ) (a x t : ℝ) :
    ‖gaussianTerm j a x t‖ ≤ major j a * Real.exp (a*x) * Real.exp (-t^2) := by
  have hf : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos _
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp _ (norm_nonneg (vertical a t)) j)
  have e : (2 * vertical a t ^ 2 + vertical a t * x).re = 2 * (a^2-t^2) + a*x := by
    simp [pow_two]
    <;> ring
  have ne := norm_le_abs_re_add_abs_im (vertical a t)
  rw [vertical_re,vertical_im] at ne
  have nt : |t| ≤ 1+t^2 := by nlinarith [sq_nonneg (|t|-1),sq_abs t]
  rw [gaussianTerm,norm_mul,norm_pow,norm_exp,e]
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
  unfold major
  calc
    _ = j.factorial * Real.exp (‖vertical a t‖ + (2*(a^2-t^2)+a*x)) := by
      rw [Real.exp_add ‖vertical a t‖];ring
    _ ≤ j.factorial * Real.exp ((|a|+1+2*a^2) + (a*x + -t^2)) := by
      apply mul_le_mul_of_nonneg_left _ hf.le
      exact Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add,Real.exp_add (a*x)];ring

theorem gauss_major_integrable (C : ℝ) :
    Integrable (fun t : ℝ => C * Real.exp (-t^2)) := by
  simpa using (integrable_exp_neg_mul_sq (b:=1) zero_lt_one).const_mul C

theorem gaussianTerm_integrable (j : ℕ) (a x : ℝ) : Integrable (gaussianTerm j a x) := by
  have hc : Continuous (gaussianTerm j a x) := by
    unfold gaussianTerm vertical
    fun_prop
  exact (gauss_major_integrable (major j a * Real.exp (a*x))).mono'
    hc.aestronglyMeasurable (.of_forall (gaussianTerm_bound j a x))

theorem gaussianTerm_dx (j : ℕ) (a x t : ℝ) :
    HasDerivAt (fun y : ℝ => gaussianTerm j a y t) (gaussianTerm (j+1) a x t) x := by
  have hx : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have h := ((((hx.const_mul (vertical a t)).const_add
    (2*vertical a t^2)).cexp).const_mul (vertical a t^j))
  unfold gaussianTerm
  rw [show vertical a t^(j+1) * exp (2*vertical a t ^ 2 + vertical a t * x) =
      vertical a t^j * (exp (2*vertical a t ^ 2 + vertical a t * x) * (vertical a t * 1)) by ring]
  exact h

theorem moment_dx (j : ℕ) (a x : ℝ) :
    HasDerivAt (moment j a) (moment (j+1) a x) x := by
  have hn : Ioo (x-1) (x+1) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=gaussianTerm j a) (F':=gaussianTerm (j+1) a)
    hn (.of_forall fun y => (gaussianTerm_integrable j a y).aestronglyMeasurable)
    (gaussianTerm_integrable j a x) (gaussianTerm_integrable (j+1) a x).aestronglyMeasurable
    ?_ (gauss_major_integrable (major (j+1) a * Real.exp (a*x+|a|)))
    (.of_forall fun t y _ => gaussianTerm_dx j a y t)).2
  filter_upwards with t y hy
  apply (gaussianTerm_bound (j+1) a y t).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (major_nonneg ..)
  have hy' : |y-x| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have h := (le_abs_self (a*(y-x))).trans
    ((abs_mul a _).le.trans (mul_le_of_le_one_right (abs_nonneg _) hy'))
  exact Real.exp_le_exp.mpr (by linarith)

theorem moment_zero (a x : ℝ) :
    moment 0 a x = ((Real.pi:ℂ)/2)^(1/2:ℂ) * exp (-((x:ℂ)^2)/8) := by
  have e (t : ℝ) : gaussianTerm 0 a x t =
      exp ((-2:ℂ)*t^2 + ((4*a+x)*I)*t + (2*(a:ℂ)^2+a*x)) := by
    rw [gaussianTerm,pow_zero,one_mul]
    congr 1
    simp only [vertical,add_sq,mul_pow,I_sq]
    ring
  unfold moment
  simp_rw [e]
  rw [integral_cexp_quadratic (b:=-2) (by norm_num),neg_neg]
  congr 2
  simp only [mul_pow,I_sq]
  ring

theorem moment_same (j : ℕ) (a b x : ℝ) : moment j a x = moment j b x := by
  induction j generalizing x with
  | zero => rw [moment_zero,moment_zero]
  | succ j ih =>
    have h := moment_dx j a x
    rw [show moment j a = moment j b from funext ih] at h
    exact h.unique (moment_dx j b x)

theorem moment_bound (j : ℕ) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖moment j 1 x‖ ≤ C * Real.exp (a*x) := by
  have hn := major_nonneg j a
  have hp : 0 ≤ ∫ t : ℝ, Real.exp (-t^2) := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨major j a * ∫ t : ℝ, Real.exp (-t^2),by positivity,fun x => ?_⟩
  rw [moment_same j 1 a,moment]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (gaussianTerm_integrable j a x).norm
    (gauss_major_integrable (major j a * Real.exp (a*x))) (gaussianTerm_bound j a x)).trans_eq
  rw [integral_const_mul]
  ring

end
end YoungWu.Band.Split
end

-- ReciprocityGainPositive
section
open Complex Finset MeasureTheory
namespace YoungWu

noncomputable def reciprocityPositiveKernel (t : ℝ) : ℂ :=
  exp ((line t)^2) * (2*exp ((line t)^2)*(1-4*(line t)^2)^2) / line t

noncomputable def reciprocityPositiveMellin (x : ℝ) : ℂ :=
  (2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ, reciprocityPositiveKernel t * (x:ℂ)^(-line t)

noncomputable def reciprocityFourthClass (κ q : ℕ) (r : ℤ) (X : ℝ) : ℂ :=
  ∑' n : ℕ, (if (n:ZMod q)=(r:ZMod q) then (n.divisors.card:ℂ) else 0) *
    (n:ℂ)^(-(1/2:ℂ)) * reciprocityFourthMellin κ ((n:ℝ)/X)

noncomputable def reciprocityFourthPhysical (q : ℕ) (r : ℤ) (X : ℝ) : ℂ :=
  (reciprocityFourthClass 0 q (-r) X + reciprocityFourthClass 0 q r X) +
    (reciprocityFourthClass 1 q (-r) X - reciprocityFourthClass 1 q r X)

noncomputable def reciprocityPositiveClass (d : ℕ) (r : ℤ) (X : ℝ) : ℂ :=
  if hd : d = 0 then 0 else
    letI : NeZero d := ⟨hd⟩
    ∑' n : ℕ, ((n.divisors.card:ℂ)*estKloosterman (r:ZMod d) (n:ZMod d)) *
      (n:ℂ)^(-(1/2:ℂ)) * reciprocityPositiveMellin ((n:ℝ)/((d:ℝ)^2/X))

noncomputable def reciprocityPositiveSum (q : ℕ) (r : ℤ) (X : ℝ) : ℂ :=
  (q:ℂ)⁻¹ * ∑ d ∈ q.divisors, reciprocityPositiveClass d r X

namespace ReciprocityPositive

private lemma controlled_const (a : ℂ) : stripExpBound (fun _ => a) :=
  ⟨‖a‖,0,norm_nonneg _,le_rfl,fun _ _ _ _ => by simp⟩

private lemma controlled_residue {q : ℕ} [NeZero q] (a : ZMod q) : stripExpBound (residueL a) := by
  apply mul_strip _ (hurwitz_strip_growth _)
  refine ⟨q,0,Nat.cast_nonneg _,le_rfl,fun s h₁ _ _ => ?_⟩
  rw [Complex.norm_natCast_cpow_of_pos (NeZero.pos q),neg_re,zero_mul,Real.exp_zero,mul_one]
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast NeZero.one_le (n := q))
    (by linarith : -s.re ≤ 1)).trans_eq (Real.rpow_one _)

private lemma controlled_dual {q : ℕ} [NeZero q] (a : ZMod q) :
    stripExpBound (estDualSum a 1) := by
  unfold estDualSum
  apply sum_strip
  intro u _
  apply mul_strip (controlled_const _)
  unfold estermann
  apply sum_strip
  intro x _
  apply sum_strip
  intro y _
  exact mul_strip (mul_strip (controlled_const _) (controlled_residue _)) (controlled_residue _)

set_option maxHeartbeats 600000 in
private lemma gaussian_poly (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, |w.re| ≤ 1 →
      ‖2*exp (w^2)*(1-4*w^2)^2‖ * Real.exp (A*|w.im|) ≤ C := by
  refine ⟨2*9^2*Real.exp (1+(2+A/2)^2),by positivity,fun w hw => ?_⟩
  let y := |w.im|
  have hy : 0 ≤ y := abs_nonneg _
  have he : 1 ≤ Real.exp y := Real.one_le_exp hy
  have hy' : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hw
  have hr : w.re^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ 1+w.re by linarith)]
  have hp : ‖1-4*w^2‖ ≤ 9 * Real.exp (y+y) := by
    calc
      _ ≤ ‖(1:ℂ)‖ + ‖4*w^2‖ := norm_sub_le ..
      _ = 1+4*(w.re^2+y^2) := by
        rw [norm_one,norm_mul,norm_pow,Complex.sq_norm,Complex.normSq_apply]
        dsimp only [y]
        rw [sq_abs]
        norm_num; ring
      _ ≤ 9 * Real.exp (y+y) := by
        rw [Real.exp_add]
        nlinarith [pow_le_pow_left₀ hy hy' 2]
  have hx : ‖exp (w^2)‖ ≤ Real.exp (1-y^2) := by
    rw [Complex.norm_exp,Real.exp_le_exp]
    dsimp only [y]
    rw [sq_abs,show (w^2).re=w.re^2-w.im^2 by simp [pow_two]]
    linarith
  rw [norm_mul,norm_mul,Complex.norm_two,norm_pow]
  calc
    _ ≤ 2*Real.exp (1-y^2)*(9*Real.exp (y+y))^2*Real.exp (A*y) := by gcongr
    _ = 2*9^2*Real.exp ((1-y^2)+(y+y)+(y+y)+A*y) := by simp only [Real.exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (y-(2+A/2))])

set_option maxHeartbeats 600000 in
private lemma controlled_row (r : ℤ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, |w.re| ≤ 1 → 1 ≤ |w.im| →
      ‖(1-4*w^2)^2 * reciprocityFourthDual r (1/2-w) d‖ ≤ C := by
  rcases eq_or_ne d 0 with rfl|hd
  · exact ⟨0,le_rfl,by simp [reciprocityFourthDual]⟩
  let _ : NeZero d := ⟨hd⟩
  obtain ⟨C,A,hC,_,hb⟩ := controlled_dual (r:ZMod d)
  obtain ⟨B,hB,gauss⟩ := gaussian_poly A
  refine ⟨B*((d:ℝ)^2*d)*C,by positivity,fun w hw ht => ?_⟩
  let z := 1/2-w
  have hre : z.re = 1/2-w.re := by simp [z]
  have him : |z.im| = |w.im| := by simp [z]
  obtain ⟨hw₁,hw₂⟩ := abs_le.mp hw
  have hD := hb z (by linarith) (by linarith) (by rwa [him])
  rw [him] at hD
  have hq : ‖((d:ℂ)^(z-1))^2 * (d:ℂ)‖ ≤ (d:ℝ)^2*d := by
    rw [norm_mul,norm_pow,norm_natCast_cpow_of_pos (NeZero.pos d),norm_natCast,sub_re,one_re]
    have hle : (d:ℝ)^(z.re-1) ≤ (d:ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast NeZero.one_le (n:=d))
        (by linarith : z.re-1 ≤ 1)).trans_eq (Real.rpow_one _)
    gcongr
  change ‖_ * reciprocityFourthDual r z d‖ ≤ _
  rw [reciprocityFourthDual,dite_eq_right hd,show 1/2-z=w by dsimp [z]; ring]
  calc
    _ = ‖2*exp (w^2)*(1-4*w^2)^2‖ * ‖((d:ℂ)^(z-1))^2*d‖ *
        ‖estDualSum (r:ZMod d) 1 z‖ := by
          rw [← norm_mul,← norm_mul]
          congr 1
          ring
    _ ≤ ‖2*exp (w^2)*(1-4*w^2)^2‖ * ((d:ℝ)^2*d) *
        (C*Real.exp (A*|w.im|)) := by gcongr
    _ = (‖2*exp (w^2)*(1-4*w^2)^2‖*Real.exp (A*|w.im|))*((d:ℝ)^2*d)*C := by ring
    _ ≤ _ := by gcongr; exact gauss w hw

private lemma entire_rows (q : ℕ) (r : ℤ) {w : ℂ}
    (hw : |w.re| ≤ 1) (h₀ : 1/2-w ≠ 0) (h₁ : 1/2-w ≠ 1) :
    reciprocityFourthEntire q r (1/2-w) =
      (q:ℂ)⁻¹*∑ d ∈ q.divisors,(1-4*w^2)^2*reciprocityFourthDual r (1/2-w) d := by
  obtain ⟨ha,hb⟩ := abs_le.mp hw
  have hl : -1 < (1/2-w).re := by simp; linarith
  have hu : (1/2-w).re < 2 := by simp; linarith
  have h := reciprocity_fourth_after_reflection q r hl hu h₀ h₁
  dsimp only at h
  rw [reciprocity_fourth_progression q r hl hu h₀ h₁,sub_sub_cancel] at h
  rw [← h,← mul_sum,mul_left_comm]

private lemma entire_bound (q : ℕ) (r : ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, |w.re| ≤ 1 → ‖reciprocityFourthEntire q r (1/2-w)‖ ≤ B := by
  choose C hC hc using controlled_row r
  let B := ‖(q:ℂ)⁻¹‖ * ∑ d ∈ q.divisors,C d
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (sum_nonneg (fun d _ => hC d))
  have compact := (isCompact_Icc (α := ℝ) (a := -1) (b := 1)).reProdIm
    (isCompact_Icc (α := ℝ) (a := -1) (b := 1))
  have cont : Continuous (fun w : ℂ => reciprocityFourthEntire q r (1/2-w)) :=
    (reciprocity_fourth_entire q r).continuous.comp (by fun_prop)
  obtain ⟨E,hE⟩ := compact.exists_bound_of_continuousOn cont.continuousOn
  refine ⟨max E B,hB.trans (le_max_right ..),fun w hw => ?_⟩
  by_cases ht : |w.im| ≤ 1
  · exact (hE w ⟨abs_le.mp hw,abs_le.mp ht⟩).trans (le_max_left ..)
  have h₀ : 1/2-w ≠ 0 := by
    intro e
    have h : w.im = 0 := by simpa using congrArg Complex.im e
    simp [h] at ht
  have h₁ : 1/2-w ≠ 1 := by
    intro e
    have h : w.im = 0 := by simpa using congrArg Complex.im e
    simp [h] at ht
  rw [entire_rows q r hw h₀ h₁,norm_mul]
  apply le_trans _ (le_max_right ..)
  exact mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans
    (sum_le_sum (fun d _ => hc d w hw (le_of_not_ge ht)))) (norm_nonneg _)

private lemma physical_integrable {κ : ℕ} (hk : κ ≤ 1) :
    Integrable (reciprocityFourthKernel κ) := by
  obtain ⟨B,_,hb⟩ := reciprocity_fourth_cut_strip hk
  have hc : Continuous (fun t : ℝ => reciprocityFourthRegularCut κ (line t)) :=
    (reciprocity_fourth_regular_cut κ).1.continuous.comp (by unfold line; fun_prop)
  have h := gammaKernel_integrable κ
  unfold reciprocityFourthKernel
  exact h.bdd_mul hc.aestronglyMeasurable (c := B) (.of_forall fun t => hb (line t) (by simp))

private lemma positive_integrable : Integrable reciprocityPositiveKernel := by
  obtain ⟨B,_,hb⟩ := gaussian_poly 0
  have hc : Continuous reciprocityPositiveKernel := by
    unfold reciprocityPositiveKernel
    have hl : Continuous line := by unfold line; fun_prop
    fun_prop (disch := first | exact line_ne_zero | exact line_ne_zero _)
  have hg : Integrable (fun t : ℝ => Real.exp 1*B*Real.exp (-t^2)) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul (Real.exp 1*B)
  apply hg.mono' hc.aestronglyMeasurable
  filter_upwards with t
  have hz : 1 ≤ ‖line t‖ := by simpa using re_le_norm (line t)
  have h := hb (line t) (by simp)
  rw [zero_mul,Real.exp_zero,mul_one] at h
  rw [reciprocityPositiveKernel,norm_div,norm_mul,norm_exp,
    show ((line t)^2).re=1-t^2 by simp [line,pow_two]]
  apply (div_le_self (by positivity) hz).trans
  apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq
  rw [sub_eq_add_neg,Real.exp_add]
  ring

private noncomputable def kernelWeight (K : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ,K t*(x:ℂ)^(-line t)

private noncomputable def weightedLine (K H : ℝ → ℂ) (X : ℝ) (t : ℝ) : ℂ :=
  (K t*(X:ℂ)^(line t))*H t

private lemma scaled_term (K : ℝ → ℂ) (a : ℕ → ℂ) {X : ℝ} (hX : 0<X)
    {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    (K t*(X:ℂ)^line t)*LSeries.term a (argLine t) n =
      (a n*(n:ℂ)^(-(1/2:ℂ)))*(K t*((((n:ℝ)/X):ℝ):ℂ)^(-line t)) := by
  have hnc : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [LSeries.term_of_ne_zero hn,argLine,Complex.cpow_add _ _ hnc,
    Complex.ofReal_div,div_cpow_ofReal_nonneg (Nat.cast_nonneg _) hX.le,ofReal_natCast]
  simp only [Complex.cpow_neg,div_eq_mul_inv,inv_inv,mul_inv]
  ring

set_option maxHeartbeats 800000 in
private lemma line_series (K H : ℝ → ℂ) (a : ℕ → ℂ) {X : ℝ} (hX : 0<X)
    (hK : Integrable K) (h : ∀ t, LSeriesHasSum a (argLine t) (H t)) :
    Integrable (weightedLine K H X) ∧
    HasSum (fun n : ℕ => a n*(n:ℂ)^(-(1/2:ℂ))*kernelWeight K ((n:ℝ)/X))
      ((2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ,weightedLine K H X t) := by
  let W (t : ℝ) := K t*(X:ℂ)^(line t)
  let b (n : ℕ) := ‖LSeries.term a (argLine 0) n‖
  have hh (t : ℝ) : HasSum (LSeries.term a (argLine t)) (H t) := h t
  have hb : Summable b := (hh 0).summable.norm
  have hw : Integrable W := by
    have hc : Continuous (fun t : ℝ => (X:ℂ)^(line t)) :=
      (show Continuous line by unfold line; fun_prop).const_cpow (Or.inl (ofReal_ne_zero.mpr hX.ne'))
    apply (hK.norm.mul_const X).mono' (hK.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    exact .of_forall fun t => by simp [norm_cpow_eq_rpow_re_of_pos hX]
  have hm (n : ℕ) : Continuous (fun t : ℝ => LSeries.term a (argLine t) n) := by
    rcases eq_or_ne n 0 with rfl|hn
    · simp; exact continuous_const
    have hs : Continuous argLine := by unfold argLine line; fun_prop
    simp only [LSeries.term_of_ne_zero hn,div_eq_mul_inv,← Complex.cpow_neg]
    exact continuous_const.mul (hs.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn)))
  have hH : AEStronglyMeasurable H volume := by
    apply aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset ℕ))
      (f := fun S t => ∑ n ∈ S,LSeries.term a (argLine t) n)
    · intro S
      exact (continuous_finsetSum S (fun n _ => hm n)).aestronglyMeasurable
    · exact .of_forall fun t => hh t
  constructor
  · unfold weightedLine
    apply (hw.norm.mul_const (∑' n,b n)).mono' (hw.aestronglyMeasurable.mul hH)
    filter_upwards with t
    rw [Pi.mul_apply,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg (W t))
    rw [← (hh t).tsum_eq]
    apply (norm_tsum_le_tsum_norm (hh t).summable.norm).trans_eq
    exact tsum_congr (fun n => by simp [b,LSeries.norm_term_eq])
  have ht : HasSum (fun n => ∫ t : ℝ,W t*LSeries.term a (argLine t) n)
      (∫ t : ℝ,W t*H t) := by
    apply hasSum_integral_of_dominated_convergence (fun n t => ‖W t‖*b n)
    · intro n
      exact hw.aestronglyMeasurable.mul (hm n).aestronglyMeasurable
    · intro n
      exact .of_forall fun t => by simp [b,LSeries.norm_term_eq]
    · exact .of_forall fun _ => hb.mul_left _
    · simpa only [tsum_mul_left] using hw.norm.mul_const (∑' n,b n)
    · exact .of_forall fun t => (hh t).mul_left _
  apply (ht.mul_left (2*(Real.pi:ℂ))⁻¹).congr_fun
  intro n
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  simp only [W,scaled_term K a hX hn,integral_const_mul,kernelWeight]
  ring

private noncomputable def inputLine (κ q : ℕ) (r : ℤ) (X : ℝ) : ℝ → ℂ :=
  weightedLine (reciprocityFourthKernel κ) (fun t => progressionEst q r (argLine t)) X

private lemma input_eval {κ q : ℕ} [NeZero q] (hk : κ ≤ 1) (r : ℤ) {X : ℝ} (hX : 0<X) :
    Integrable (inputLine κ q r X) ∧
    (2*(Real.pi:ℂ))⁻¹ * (∫ t : ℝ,inputLine κ q r X t) = reciprocityFourthClass κ q r X := by
  let a (n : ℕ) := if (n:ZMod q)=(r:ZMod q) then (n.divisors.card:ℂ) else 0
  have h := line_series (reciprocityFourthKernel κ) (fun t => progressionEst q r (argLine t))
    a hX (physical_integrable hk) (fun t => progression_divisor_series r (by rw [re_argLine]; norm_num))
  exact ⟨h.1,h.2.tsum_eq.symm⟩

private noncomputable def dualLine (r : ℤ) (X : ℝ) (d : ℕ) (t : ℝ) : ℂ :=
  if hd : d = 0 then 0 else
    letI : NeZero d := ⟨hd⟩
    weightedLine reciprocityPositiveKernel (fun y => estDualSum (r:ZMod d) 1 (argLine y))
      ((d:ℝ)^2/X) t

set_option maxHeartbeats 600000 in
private lemma dual_eval (r : ℤ) {X : ℝ} (hX : 0<X) (d : ℕ) (hd : 0<d) :
    Integrable (dualLine r X d) ∧
    (2*(Real.pi:ℂ))⁻¹ * (∫ t : ℝ,dualLine r X d t) = reciprocityPositiveClass d r X := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let a (n : ℕ) := (n.divisors.card:ℂ)*estKloosterman (r:ZMod d) (n:ZMod d)
  have h := line_series reciprocityPositiveKernel (fun t => estDualSum (r:ZMod d) 1 (argLine t))
    a (by positivity : 0 < (d:ℝ)^2/X) positive_integrable
    (fun t => reciprocity_fourth_series r (by rw [re_argLine]; norm_num) d)
  unfold dualLine reciprocityPositiveClass
  simp only [dite_eq_right hd.ne']
  exact ⟨h.1,h.2.tsum_eq.symm⟩

private noncomputable def A (q : ℕ) (r : ℤ) (X : ℝ) (w : ℂ) : ℂ :=
  (X:ℂ)^w * reciprocityFourthEntire q r (1/2-w)

private lemma bounded_A (q : ℕ) (r : ℤ) {X : ℝ} (hX : 0<X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, |w.re| ≤ 1 → ‖A q r X w‖ ≤ B := by
  obtain ⟨C,hC,h⟩ := entire_bound q r
  refine ⟨max X X⁻¹*C,by positivity,fun w hw => ?_⟩
  rw [A,norm_mul,norm_cpow_eq_rpow_re_of_pos hX]
  apply mul_le_mul _ (h w hw) (norm_nonneg _) (by positivity)
  rcases le_total 1 X with h|h
  · exact ((Real.rpow_le_rpow_of_exponent_le h (abs_le.mp hw).2).trans_eq
      (Real.rpow_one _)).trans (le_max_left ..)
  · exact ((Real.rpow_le_rpow_of_exponent_ge hX h (abs_le.mp hw).1).trans_eq
      (Real.rpow_neg_one _)).trans (le_max_right ..)

private lemma phase_to_dual {d : ℕ} (hd : 0<d) {X : ℝ} (hX : 0<X) (w : ℂ) :
    (X:ℂ)^(-w) * (((d:ℂ)^(1/2+w-1))^2*(d:ℂ)) = ((((d:ℝ)^2/X):ℝ):ℂ)^w := by
  have hdc : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hp : ((d:ℂ)^(1/2+w-1))^2*(d:ℂ) = ((d:ℂ)^w)^2 := by
    rw [sq,sq,← Complex.cpow_add _ _ hdc,← Complex.cpow_add _ _ hdc]
    conv_lhs => rhs; rw [← Complex.cpow_one (d:ℂ)]
    rw [← Complex.cpow_add _ _ hdc]
    congr 1
    ring
  rw [hp,ofReal_div,div_cpow_ofReal_nonneg (sq_nonneg _) hX.le,pow_two (d:ℝ),
    Complex.ofReal_mul,ofReal_natCast,Complex.natCast_mul_natCast_cpow,Complex.cpow_neg]
  ring

private lemma dual_factor {d : ℕ} (hd : 0<d) (r : ℤ) {X : ℝ} (hX : 0<X) (t : ℝ) :
    exp ((line t)^2) * ((X:ℂ)^(-line t) *
      ((1-4*(line t)^2)^2 * reciprocityFourthDual r (1/2+line t) d)) / line t =
      dualLine r X d t := by
  let _ : NeZero d := ⟨hd.ne'⟩
  simp only [dualLine,dite_eq_right hd.ne',weightedLine,reciprocityFourthDual,
    reciprocityPositiveKernel,argLine,← phase_to_dual hd hX,
    show (1:ℂ)/2-(1/2+line t) = -line t by ring,neg_sq]
  ring

private lemma input_form (q : ℕ) (r : ℤ) (X : ℝ) (t : ℝ) :
    exp ((line t)^2) * A q r X (line t) / line t =
      (inputLine 0 q (-r) X t + inputLine 0 q r X t) +
      (inputLine 1 q (-r) X t - inputLine 1 q r X t) := by
  have h := reciprocity_fourth_afe_input q r t
  dsimp only at h
  dsimp only [A,inputLine,weightedLine]
  calc
    _ = (X:ℂ)^(line t) *
        (exp ((line t)^2) / line t * reciprocityFourthEntire q r (1/2-line t)) := by ring
    _ = _ := by rw [← h]; ring

private lemma dual_form (q : ℕ) (r : ℤ) {X : ℝ} (hX : 0<X) (t : ℝ) :
    exp ((line t)^2) * A q r X (-line t) / line t =
      (q:ℂ)⁻¹ * ∑ d ∈ q.divisors,dualLine r X d t := by
  have hr : (1/2- -line t).re=3/2 := by simp; ring
  have h₀ : 1/2- -line t ≠ 0 := by intro h; rw [h,zero_re] at hr; norm_num at hr
  have h₁ : 1/2- -line t ≠ 1 := by intro h; rw [h,one_re] at hr; norm_num at hr
  rw [A,entire_rows q r (by simp) h₀ h₁,sub_neg_eq_add,neg_sq]
  simp only [mul_sum, sum_div]
  apply sum_congr rfl
  intro d hd
  rw [← dual_factor (Nat.pos_of_mem_divisors hd) r hX t]
  ring

private lemma input_value {q : ℕ} [NeZero q] (r : ℤ) {X : ℝ} (hX : 0<X) :
    let J := fun t : ℝ => exp ((line t)^2) * A q r X (line t) / line t
    Integrable J ∧ (2*(Real.pi:ℂ))⁻¹*(∫ t : ℝ,J t) = reciprocityFourthPhysical q r X := by
  dsimp only
  simp_rw [input_form]
  obtain ⟨h₁,e₁⟩ := input_eval (q:=q) (by decide : 0 ≤ 1) (-r) hX
  obtain ⟨h₂,e₂⟩ := input_eval (q:=q) (by decide : 0 ≤ 1) r hX
  obtain ⟨h₃,e₃⟩ := input_eval (q:=q) (by decide : 1 ≤ 1) (-r) hX
  obtain ⟨h₄,e₄⟩ := input_eval (q:=q) (by decide : 1 ≤ 1) r hX
  refine ⟨(h₁.add h₂).add (h₃.sub h₄),?_⟩
  have ha : Integrable (fun t => inputLine 0 q (-r) X t + inputLine 0 q r X t) := h₁.add h₂
  rw [integral_add ha (h₃.sub' h₄),integral_add h₁ h₂,integral_sub h₃ h₄,
    mul_add,mul_add,mul_sub,e₁,e₂,e₃,e₄,reciprocityFourthPhysical]

private lemma dual_value (q : ℕ) (r : ℤ) {X : ℝ} (hX : 0<X) :
    let J := fun t : ℝ => exp ((line t)^2) * A q r X (-line t) / line t
    Integrable J ∧ (2*(Real.pi:ℂ))⁻¹*(∫ t : ℝ,J t) = reciprocityPositiveSum q r X := by
  dsimp only
  simp_rw [dual_form q r hX]
  have h (d : ℕ) (hd : d ∈ q.divisors) := (dual_eval r hX d (Nat.pos_of_mem_divisors hd)).1
  refine ⟨(integrable_finsetSum _ h).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ h,mul_left_comm,reciprocityPositiveSum]
  apply congrArg ((q:ℂ)⁻¹ * ·)
  rw [mul_sum]
  exact sum_congr rfl (fun d hd => (dual_eval r hX d (Nat.pos_of_mem_divisors hd)).2)

end ReciprocityPositive

open ReciprocityPositive in

theorem reciprocity_fourth_positive {q : ℕ} [NeZero q] (r : ℤ) {X : ℝ} (hX : 0<X) :
    reciprocityFourthPhysical q r X + reciprocityPositiveSum q r X =
      reciprocityFourthEntire q r (1/2) := by
  let G := A q r X
  let B := fun w : ℂ => G w + G (-w)
  have hdG : Differentiable ℂ G :=
    (differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hX.ne'))).mul
      ((reciprocity_fourth_entire q r).comp (by fun_prop : Differentiable ℂ (fun w : ℂ => 1/2-w)))
  have hd : Differentiable ℂ B := hdG.add (hdG.comp differentiable_neg)
  have he (w : ℂ) : B (-w) = B w := by simp only [B,neg_neg,add_comm]
  obtain ⟨C,hC,hb⟩ := bounded_A q r hX
  have hbound (w : ℂ) (hw : |w.re| ≤ 1) : ‖B w‖ ≤ C+C :=
    (norm_add_le ..).trans (add_le_add (hb w hw) (hb (-w) (by simpa using hw)))
  have hs := symmetric_contour hd he (add_nonneg hC hC) hbound
  obtain ⟨hi,ei⟩ := input_value (q:=q) r hX
  obtain ⟨hj,ej⟩ := dual_value q r hX
  change (∫ t : ℝ, exp ((line t)^2)*B (line t)/line t) = _ at hs
  simp only [B,G,mul_add,add_div] at hs
  rw [integral_add hi hj] at hs
  rw [← ei,← ej,← mul_add,hs]
  simp only [A,neg_zero,Complex.cpow_zero,one_mul,sub_zero]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

theorem reciprocity_fourth_positive_difference {q : ℕ} [NeZero q] (r : ℤ) {X Y : ℝ}
    (hX : 0<X) (hY : 0<Y) :
    reciprocityFourthPhysical q r X - reciprocityFourthPhysical q r Y =
      reciprocityPositiveSum q r Y - reciprocityPositiveSum q r X := by
  linear_combination reciprocity_fourth_positive (q:=q) r hX -
    reciprocity_fourth_positive (q:=q) r hY

end YoungWu

namespace YoungWu

end YoungWu

namespace YoungWu
open ReciprocityPositive

private lemma reciprocity_positive_integrable {x : ℝ} (hx : 0<x) :
    Integrable (fun t : ℝ => reciprocityPositiveKernel t * (x:ℂ)^(-line t)) := by
  have hc : Continuous (fun t : ℝ => (x:ℂ)^(-line t)) :=
    (show Continuous (fun t : ℝ => -line t) by unfold line; fun_prop).const_cpow
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  apply (positive_integrable.norm.mul_const x⁻¹).mono'
    (positive_integrable.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  exact .of_forall fun t => by simp [Complex.norm_cpow_eq_rpow_re_of_pos hx,Real.rpow_neg_one]

theorem reciprocity_positive_mellin_inv {x : ℝ} (hx : 0<x) :
    reciprocityPositiveMellin x + reciprocityPositiveMellin x⁻¹ = 2 := by
  let G (w : ℂ) := 2*exp (w^2)*(1-4*w^2)^2
  let F (w : ℂ) := G w * ((x:ℂ)^(-w)+(x:ℂ)^w)
  have hg : Differentiable ℂ G := by unfold G; fun_prop
  have hc : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hd : Differentiable ℂ F := hg.mul
    ((differentiable_neg.const_cpow (Or.inl hc)).add (differentiable_id.const_cpow (Or.inl hc)))
  have he (w : ℂ) : F (-w) = F w := by simp only [F,G,neg_sq,neg_neg,add_comm]
  obtain ⟨B,hB,hg'⟩ := gaussian_poly 0
  let C := max x x⁻¹
  have hC : 0 ≤ C := hx.le.trans (le_max_left ..)
  have hpow (w : ℂ) (hw : |w.re| ≤ 1) : ‖(x:ℂ)^w‖ ≤ C := by
    rw [norm_cpow_eq_rpow_re_of_pos hx]
    rcases le_total 1 x with h|h
    · exact ((Real.rpow_le_rpow_of_exponent_le h (abs_le.mp hw).2).trans_eq
        (Real.rpow_one _)).trans (le_max_left ..)
    · exact ((Real.rpow_le_rpow_of_exponent_ge hx h (abs_le.mp hw).1).trans_eq
        (Real.rpow_neg_one _)).trans (le_max_right ..)
  have hb (w : ℂ) (hw : |w.re| ≤ 1) : ‖F w‖ ≤ B*(C+C) := by
    have hgw : ‖G w‖ ≤ B := by simpa only [zero_mul,Real.exp_zero,mul_one] using hg' w hw
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul hgw ((norm_add_le ..).trans
      (add_le_add (hpow (-w) (by simpa using hw)) (hpow w hw))) (norm_nonneg _) hB
  have H := symmetric_contour hd he (mul_nonneg hB (add_nonneg hC hC)) hb
  change (∫ t : ℝ,exp ((line t)^2)*F (line t)/line t) = _ at H
  have eq (t : ℝ) : exp ((line t)^2)*F (line t)/line t =
      reciprocityPositiveKernel t * (x:ℂ)^(-line t) +
      reciprocityPositiveKernel t * ((x⁻¹:ℝ):ℂ)^(-line t) := by
    rw [ofReal_inv,inv_cpow_ofReal_nonneg hx.le,Complex.cpow_neg,inv_inv]
    dsimp only [F,G,reciprocityPositiveKernel]
    rw [Complex.cpow_neg]
    ring
  simp_rw [eq] at H
  rw [integral_add (reciprocity_positive_integrable hx)
    (reciprocity_positive_integrable (inv_pos.mpr hx))] at H
  have hz : F 0 = 4 := by norm_num [F,G]
  rw [reciprocityPositiveMellin,reciprocityPositiveMellin,← mul_add,H,hz]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  norm_num

end YoungWu
end

-- RSLog
section
open Complex MeasureTheory
namespace YoungWu.Band.Split


noncomputable section

def c : ℂ := (2*(Real.pi:ℂ))⁻¹
def short (κ : ℕ) (p m t : ℝ) :=
  c * reciprocityFourthKernel κ t * exp (line t * ↑(Real.log p - Real.log m))
def long (p n t : ℝ) :=
  c * gauss (line t) * exp (line t * ↑(Real.log p - Real.log n))
def density (x : ℝ) := c * ∫ t : ℝ, gauss (line t) * exp (line t * x)

theorem gauss_line_integrable : Integrable (fun t : ℝ => gauss (line t)) := by
  obtain ⟨B,_,hb⟩ := YoungWu.ReciprocityPositive.gaussian_poly 0
  have hc : Continuous (fun t : ℝ => gauss (line t)) := by
    unfold line gauss pol
    fun_prop
  have hg : Integrable (fun t : ℝ => Real.exp 1*B*Real.exp (-t^2)) := by
    simpa using (integrable_exp_neg_mul_sq (b:=1) zero_lt_one).const_mul (Real.exp 1*B)
  apply hg.mono' hc.aestronglyMeasurable
  filter_upwards with t
  have h := hb (line t) (by simp)
  rw [zero_mul,Real.exp_zero,mul_one,norm_mul,norm_mul,norm_ofNat] at h
  have j : ‖exp (line t ^ 2)‖ * ‖(1-4*line t^2)^2‖ ≤ B := by
    linarith only [h,mul_nonneg (norm_nonneg (exp (line t ^ 2)))
      (norm_nonneg ((1-4*line t^2)^2))]
  rw [gauss,pol,show (2:ℂ)*line t^2=line t^2+line t^2 by ring,Complex.exp_add,
    mul_assoc,norm_mul,norm_mul]
  have e : ‖exp (line t ^ 2)‖ = Real.exp 1 * Real.exp (-t^2) := by
    rw [norm_exp,← Real.exp_add]
    simp [line,sq]
    <;> ring
  exact (mul_le_mul_of_nonneg_left j (norm_nonneg _)).trans_eq (by rw [e];ring)

theorem translate_integrable {A : ℝ → ℂ} (h : Integrable A) (u : ℝ) :
    Integrable (fun t : ℝ => c * A t * exp (line t * u)) := by
  have hc : Continuous (fun t => exp (line t * u)) := by unfold line;fun_prop
  exact (h.const_mul c).mul_bdd hc.aestronglyMeasurable (c := Real.exp u)
    (.of_forall fun t => by simp [Complex.norm_exp])

theorem short_integrable {κ : ℕ} (hk : κ ≤ 1) (p m : ℝ) :
    Integrable (short κ p m) := translate_integrable (YoungWu.ReciprocityPositive.physical_integrable hk) _
theorem long_integrable (p n : ℝ) : Integrable (long p n) :=
  translate_integrable gauss_line_integrable _

variable {p n m : ℝ}

theorem pos_cpow {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x:ℂ)^z = exp (z * ↑(Real.log x)) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),ofReal_log hx.le,mul_comm]

theorem split_exponential (hp : 0 < p) (hn : 0 < n) (hm : 0 < m)
    (s t : ℝ) :
    ((n:ℂ)/m)^(-vertical 0 s) * ((↑(n*m/p^2):ℂ)^(-line t)) =
      exp (line (t-s) * ↑(Real.log p - Real.log m)) *
      exp (line (t+s) * ↑(Real.log p - Real.log n)) := by
  rw [← ofReal_div, pos_cpow (by positivity : 0<n/m),
    pos_cpow (by positivity : 0<n*m/p^2),← exp_add,← exp_add]
  congr 1
  rw [Real.log_div hn.ne' hm.ne',Real.log_div (by positivity) (by positivity),
    Real.log_mul hn.ne' hm.ne',Real.log_pow]
  simp only [vertical,line,ofReal_sub,ofReal_mul,ofReal_add,ofReal_ofNat,
    ofReal_zero,Nat.cast_ofNat]
  ring

theorem window_exp {T U : ℝ} (ht : 0 < T) (hu : 0 < U) (s : ℝ) :
    window T U (vertical 0 s) =
      (exp (2*vertical 0 s * ↑(Real.log U)) - exp (2*vertical 0 s * ↑(Real.log T))) /
        vertical 0 s := by
  rw [window,pos_cpow hu,pos_cpow ht]

end
end YoungWu.Band.Split
end

-- RSDensity
section
open Complex MeasureTheory Filter
open scoped ContDiff
namespace YoungWu.Band.Split
noncomputable section

def familyGaussian (j : ℕ) (x : ℝ) : ℂ :=
  c * (moment j 1 x - 8 * moment (j+2) 1 x + 16 * moment (j+4) 1 x)

theorem density_eq : density = familyGaussian 0 := by
  funext x
  have a := gaussianTerm_integrable 0 1 x
  have b := (gaussianTerm_integrable (0+2) 1 x).const_mul (8:ℂ)
  have d := (gaussianTerm_integrable (0+4) 1 x).const_mul (16:ℂ)
  have h : Integrable (fun t => gaussianTerm 0 1 x t - 8 * gaussianTerm (0+2) 1 x t) := a.sub b
  rw [density,familyGaussian,moment,moment,moment,← integral_const_mul (8:ℂ),
    ← integral_const_mul (16:ℂ),← integral_sub a b,← integral_add h d]
  congr 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [gauss,pol,gaussianTerm,vertical,line,ofReal_one,exp_add]
  ring

theorem moment_smooth (j : ℕ) (a : ℝ) : ContDiff ℝ ∞ (moment j a) := by
  induction j with
  | zero =>
    simp_rw [show moment 0 a = fun x : ℝ =>
        ((Real.pi:ℂ)/2)^(1/2:ℂ) * exp (-((x:ℂ)^2)/8) from funext (moment_zero a)]
    have h : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
    fun_prop
  | succ j ih =>
    rw [show moment (j+1) a = deriv (moment j a) from
      funext fun x => (moment_dx j a x).deriv.symm]
    exact (contDiff_infty_iff_deriv.mp ih).2

theorem density_smooth : ContDiff ℝ ∞ density := by
  rw [density_eq]
  exact contDiff_const.mul (((moment_smooth 0 1).sub
    (contDiff_const.mul (moment_smooth (0+2) 1))).add
    (contDiff_const.mul (moment_smooth (0+4) 1)))

theorem familyGaussian_dx (j : ℕ) (x : ℝ) :
    HasDerivAt (familyGaussian j) (familyGaussian (j+1) x) x := by
  have h := (((moment_dx j 1 x).sub ((moment_dx (j+2) 1 x).const_mul (8:ℂ))).add
    ((moment_dx (j+4) 1 x).const_mul (16:ℂ))).const_mul c
  exact h

theorem density_jet (j : ℕ) : iteratedDeriv j density = familyGaussian j := by
  induction j with
  | zero => rw [iteratedDeriv_zero,density_eq]
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun x => (familyGaussian_dx j x).deriv

theorem density_bound (j : ℕ) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖iteratedDeriv j density x‖ ≤ C * Real.exp (a*x) := by
  obtain ⟨A,ap,ha⟩ := moment_bound j a
  obtain ⟨B,bp,hb⟩ := moment_bound (j+2) a
  obtain ⟨D,dp,hd⟩ := moment_bound (j+4) a
  refine ⟨‖c‖*(A+8*B+16*D),by positivity,fun x => ?_⟩
  rw [density_jet,familyGaussian,norm_mul,mul_assoc,add_mul,add_mul,mul_assoc (8:ℝ),
    mul_assoc (16:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le ..).trans (add_le_add ((norm_sub_le ..).trans
    (add_le_add (ha x) ?_)) ?_)
  · rw [norm_mul,norm_ofNat]
    exact mul_le_mul_of_nonneg_left (hb x) (by norm_num)
  · rw [norm_mul,norm_ofNat]
    exact mul_le_mul_of_nonneg_left (hd x) (by norm_num)

theorem density_exp (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖density x‖ ≤ C * Real.exp (a*x) := by
  simpa only [iteratedDeriv_zero] using density_bound 0 a

end
end YoungWu.Band.Split
end

-- RSFreeze
section
open Real Set Filter
open scoped ContDiff Topology
namespace YoungWu.Band.Split
open YoungWu.Angle.RA
noncomputable section

theorem W_deriv_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖deriv W x‖ ≤ C := by
  obtain ⟨U,hU,h⟩ := W_upper
  refine ⟨U * exp 1,by positivity,fun x => ?_⟩
  rcases le_or_gt (-(1/2):ℝ) x with hx|hx
  · have a := h 1 (by decide) x
    rw [iteratedDeriv_one] at a
    exact a.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hU.le)
  · have ev : W =ᶠ[𝓝 x] (fun _ => (1:ℂ)) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact W_one hy.le
    rw [ev.deriv_eq,deriv_const,norm_zero]
    positivity

def shape (N L x : ℝ) : ℂ :=
  (exp (-(1/2)*x):ℂ) * density (log N-x) * W (L-x)

def shapeJet (N L x : ℝ) : ℂ :=
  ((↑(exp (-(1/2)*x) * (-(1/2):ℝ)) : ℂ) * density (log N-x) +
    (exp (-(1/2)*x):ℂ) * -deriv density (log N-x)) * W (L-x) +
    (exp (-(1/2)*x):ℂ) * density (log N-x) * -deriv W (L-x)

theorem shift_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (c x : ℝ) :
    HasDerivAt (fun y => f (c-y)) (-deriv f (c-x)) x := by
  have h := ((contDiff_infty_iff_deriv.mp hf).1 (c-x)).hasDerivAt.scomp x
    ((hasDerivAt_id' x).const_sub c)
  simpa only [Function.comp_def,neg_smul,one_smul] using h

theorem shape_dx (N L x : ℝ) : HasDerivAt (shape N L) (shapeJet N L x) x := by
  have h : HasDerivAt (fun y => (exp (-(1/2)*y):ℂ)) (↑(exp (-(1/2)*x) * (-(1/2):ℝ))) x := by
    simpa only [mul_one] using
      (((hasDerivAt_id' x).const_mul (-(1/2):ℝ)).exp).ofReal_comp
  exact (h.mul (shift_deriv density_smooth (log N) x)).mul (shift_deriv W_smooth L x)

set_option maxHeartbeats 500000 in
theorem shapeJet_bdd :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N L x : ℝ,
      ‖shapeJet N L x‖ ≤ C * exp (log N / 8 - 5*x/8) := by
  obtain ⟨V,hv,b⟩ := W_deriv_bdd
  obtain ⟨A,ha,g⟩ := density_exp (1/8)
  obtain ⟨B,hb,d⟩ := density_bound 1 (1/8)
  rw [iteratedDeriv_one] at d
  refine ⟨A/2+B+A*V,by positivity,fun N L x => ?_⟩
  let e := exp (-(1/2)*x)
  let q := exp (1/8 * (log N-x))
  have he : 0 < e := exp_pos _
  have hq : 0 < q := exp_pos _
  have w : ‖(e:ℂ)‖ = e := by rw [Complex.norm_real,norm_of_nonneg he.le]
  have w' : ‖(↑(e * (-(1/2):ℝ)):ℂ)‖ = e * (1/2) := by
    rw [Complex.norm_real,norm_mul,norm_of_nonneg he.le,norm_neg,norm_of_nonneg (by norm_num)]
  have a := g (log N-x)
  have c := d (log N-x)
  have z := W_norm (L-x)
  rw [shapeJet]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul _ (-deriv W (L-x)),norm_mul (↑(exp (-(1/2)*x)):ℂ),norm_neg]
  apply (add_le_add
    (mul_le_of_le_one_right (norm_nonneg _) z)
    (mul_le_mul (mul_le_mul (le_of_eq w) a (norm_nonneg _) he.le) (b _) (norm_nonneg _)
      (by positivity))).trans
  apply (add_le_add_left (norm_add_le ..) _).trans
  rw [norm_mul,norm_mul,norm_neg]
  apply (add_le_add_left (add_le_add
    (mul_le_mul (le_of_eq w') a (norm_nonneg _) (by positivity))
    (mul_le_mul (le_of_eq w) c (norm_nonneg _) he.le)) _).trans_eq
  rw [show exp (log N / 8 - 5*x/8) = e * exp (1/8 * (log N-x)) by
    unfold e;rw [← Real.exp_add];congr 1;ring]
  ring

theorem shape_bdd (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N L x : ℝ,
      ‖shape N L x‖ ≤ C * exp (s * log N - (1/2+s)*x) := by
  obtain ⟨C,hc,h⟩ := density_exp s
  refine ⟨C,hc,fun N L x => ?_⟩
  rw [shape,norm_mul,norm_mul,Complex.norm_real,norm_of_nonneg (exp_pos _).le]
  apply (mul_le_of_le_one_right (by positivity) (W_norm _)).trans
  apply (mul_le_mul_of_nonneg_left (h _) (exp_pos _).le).trans_eq
  rw [mul_left_comm,← Real.exp_add]
  congr 2
  ring

set_option maxHeartbeats 500000 in
theorem shape_gap :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N L a n : ℝ, 0 < a → a/2 ≤ n →
      ‖shape N L (log n) - shape N L (log a)‖ ≤
        C * exp (log N / 8 - 5*log a/8) * (|n-a|/a) := by
  obtain ⟨C,hc,h⟩ := shapeJet_bdd
  refine ⟨C * exp (5*log 2/8)*2,by positivity,fun N L a n ha hn => ?_⟩
  have half : 0 < a/2 := by positivity
  have hla : a/2 ≤ a := by linarith
  have loggap : ‖log n - log a‖ ≤ (a/2)⁻¹ * |n-a| := by
    rw [← Real.norm_eq_abs (n-a)]
    apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f':=fun x : ℝ => x⁻¹) _ _ (convex_Ici (a/2)) hla hn
    · exact fun x hx => (hasDerivAt_log (half.trans_le hx).ne').hasDerivWithinAt
    · intro x hx
      rw [norm_of_nonneg (inv_nonneg.mpr (half.trans_le hx).le)]
      exact inv_anti₀ half hx
  have slope := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (C:=C*exp (log N/8-5*log (a/2)/8))
    (fun x _ => (shape_dx N L x).hasDerivWithinAt)
    (fun x (hx : x ∈ Ici (log (a/2))) => (h N L x).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [mem_Ici.mp hx])) hc))
    (convex_Ici (log (a/2))) (log_le_log half hla) (log_le_log half hn)
  apply (slope.trans (mul_le_mul_of_nonneg_left loggap (by positivity))).trans_eq
  rw [log_div ha.ne' (by norm_num),show log N/8-5*(log a-log 2)/8 =
    5*log 2/8+(log N/8-5*log a/8) by ring, Real.exp_add]
  ring

end
end YoungWu.Band.Split
end

-- RSMass
section
open Complex MeasureTheory
open scoped Pointwise
namespace YoungWu.Band.Split
noncomputable section

def mass (n : ℕ) : ℝ := (n.divisors.card:ℝ) / Real.sqrt n
def damp (n : ℕ) : ℝ := mass n / n
def row (κ : ℕ) (X : ℝ) (m : ℕ) : ℂ :=
  (mass m:ℂ) * reciprocityFourthMellin κ ((m:ℝ)/X)

@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]
@[simp] theorem damp_zero : damp 0 = 0 := by simp [damp]
@[simp] theorem row_zero (κ : ℕ) (X : ℝ) : row κ X 0 = 0 := by simp [row]

theorem mass_nonneg (n : ℕ) : 0 ≤ mass n := by unfold mass;positivity
theorem damp_nonneg (n : ℕ) : 0 ≤ damp n := div_nonneg (mass_nonneg _) (Nat.cast_nonneg _)

@[simp] theorem mass_norm (n : ℕ) : ‖(mass n:ℂ)‖ = mass n := by
  rw [Complex.norm_real,Real.norm_of_nonneg (mass_nonneg _)]

theorem mass_eq (n : ℕ) :
    (n.divisors.card:ℂ)*(n:ℂ)^(-(1/2:ℂ)) = (mass n:ℂ) := by
  have h : (n:ℂ)^(1/2:ℂ) = (Real.sqrt n:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (Nat.cast_nonneg n)]
    norm_num
  rw [Complex.cpow_neg,h,mass,ofReal_div,ofReal_natCast,div_eq_mul_inv]

theorem damp_summable : Summable damp := by
  have h := progression_divisor_series (q:=1) 0 (s:=argLine 0) (by simp;norm_num)
  unfold LSeriesHasSum at h
  apply h.summable.norm.congr
  intro n
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  rw [ite_eq_right hn,ite_eq_left (Subsingleton.elim _ _),norm_natCast,re_argLine,
    show (3:ℝ)/2=1/2+1 by norm_num,Real.rpow_add (by positivity),Real.rpow_one,
    ← Real.sqrt_eq_rpow,damp,mass]
  ring

theorem mass_mul (a b : ℕ) : mass (a*b) ≤ mass a * mass b := by
  have h : (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
    rw [Nat.divisors_mul, Finset.mul_def,← Finset.card_product]
    exact Finset.card_image_le
  rw [mass,mass,mass,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),div_mul_div_comm]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem damp_mul (a b : ℕ) : damp (a*b) ≤ damp a * damp b := by
  rw [damp,damp,damp,Nat.cast_mul,div_mul_div_comm]
  exact div_le_div_of_nonneg_right (mass_mul _ _) (by positivity)

theorem damp_prime {p : ℕ} (hp : p.Prime) :
    damp p = 2 / Real.sqrt p / p := by
  rw [damp,mass,Nat.Prime.divisors hp]
  simp [Ne.symm hp.ne_one]

def majorD (κ : ℕ) := ‖c‖ * ∫ t : ℝ, ‖reciprocityFourthKernel κ t‖

theorem majorD_nonneg (κ : ℕ) : 0 ≤ majorD κ :=
  mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)

theorem D_bound (κ : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖reciprocityFourthMellin κ x‖ ≤ majorD κ * x⁻¹ := by
  rw [reciprocityFourthMellin,norm_mul]
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)).trans_eq
  simp only [norm_mul,norm_cpow_eq_rpow_re_of_pos hx,neg_re,re_line,Real.rpow_neg_one,
    integral_mul_const,majorD,c,mul_assoc]

theorem row_bound (κ : ℕ) {X : ℝ} (hx : 0 < X) (m : ℕ) :
    ‖row κ X m‖ ≤ majorD κ * X * damp m := by
  rcases eq_or_ne m 0 with rfl|hm
  · simp
  rw [row,norm_mul,mass_norm]
  apply (mul_le_mul_of_nonneg_left (D_bound κ (by positivity : 0 < (m:ℝ)/X))
    (mass_nonneg _)).trans_eq
  rw [inv_div,damp]
  ring

theorem row_summable (κ : ℕ) {X : ℝ} (hx : 0 < X) : Summable (row κ X) :=
  (damp_summable.mul_left (majorD κ * X)).of_norm_bounded (row_bound κ hx)

theorem class_series (κ q : ℕ) (r : ℤ) {X : ℝ} (hx : 0 < X) :
    HasSum (fun m : ℕ => if (m:ZMod q) = (r:ZMod q) then row κ X m else 0)
      (reciprocityFourthClass κ q r X) := by
  classical
  have h := (row_summable κ hx).indicator {m | (m:ZMod q) = (r:ZMod q)}
  let f := fun m : ℕ => if (m:ZMod q) = (r:ZMod q) then row κ X m else 0
  have hf : Summable f := by
    apply h.congr
    intro m
    by_cases he : (m:ZMod q) = (r:ZMod q) <;> simp [f,Set.indicator,he]
  show HasSum f _
  have e : reciprocityFourthClass κ q r X = ∑' m, f m := by
    apply tsum_congr
    intro m
    dsimp only [f,row]
    split
    · rw [mass_eq]
    · simp
  rw [e]
  exact hf.hasSum

end
end YoungWu.Band.Split
end

-- RSProfile
section
open Real Finset
namespace YoungWu.Band.Split
open YoungWu.Angle.RA
noncomputable section

def home (N : ℝ) (n : ℕ) := (mass n:ℂ) * density (log N - log n)
def cut (a : ℕ) : Finset ℕ := Icc 1 ⌊√(2*(a:ℝ))⌋₊
def shaped (N : ℝ) (a d : ℕ) := shape N (2*log d) (log a)
def freeze (N : ℝ) (a k : ℕ) : ℂ :=
  2 * ∑ d ∈ cut a, if d ∣ k then shaped N a d else 0

@[simp] theorem home_zero (N : ℝ) : home N 0 = 0 := by simp [home]

theorem sqrt_ep {n : ℕ} (hn : 0 < n) : √(n:ℝ) = ep (1/2) n := by
  rw [ep_real _ hn,Real.sqrt_eq_rpow]

theorem mass_ep {n : ℕ} (hn : 0 < n) : mass n = n.divisors.card * ep (-(1/2)) n := by
  rw [mass,sqrt_ep hn,ep,ep,neg_mul,Real.exp_neg,div_eq_mul_inv]

theorem shaped_zero {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (hn : d ∉ cut a)
    (N : ℝ) : shaped N a d = 0 := by
  have q : ⌊√(2*(a:ℝ))⌋₊ < d := by
    by_contra! h
    exact hn (mem_Icc.mpr ⟨hd,h⟩)
  have le := Nat.lt_of_floor_lt q
  have sq : 2*(a:ℝ) ≤ (d:ℝ)^2 :=
    (Real.sqrt_le_iff.mp (by exact le.le : √(2*(a:ℝ)) ≤ d)).2
  have l := log_le_log (by positivity) sq
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at l
  rw [shaped,shape,W_zero_log (by linarith : log 2 ≤ 2*log d-log a),mul_zero]

theorem freeze_div {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (N : ℝ) :
    freeze N a k = 2 * ∑ d ∈ k.divisors, shaped N a d := by
  have e : (cut a).filter (fun d => d ∣ k) = k.divisors.filter (fun d => d ∈ cut a) := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,hk.ne',ne_eq,not_false_eq_true,true_and,and_comm]
  rw [freeze,← sum_filter,e,sum_subset (filter_subset _ _)]
  exact fun d hd hn => shaped_zero ha (Nat.pos_of_mem_divisors hd)
    (fun h => hn (mem_filter.mpr ⟨hd,h⟩)) N

theorem freeze_self (N : ℝ) (n : ℕ) : freeze N n n = home N n := by
  rcases eq_zero_or_pos n with rfl|hn
  · simp [freeze,cut]
  rw [freeze_div hn hn,home,mass_ep hn,Complex.ofReal_mul,Complex.ofReal_natCast,← W_divisors n]
  simp only [shaped,shape,ep,← mul_sum]
  ring

theorem freeze_bound (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, ∀ a k : ℕ, 0 < a → 0 < k →
      ‖freeze N a k‖ ≤ C * k.divisors.card * exp (s * log N) * ep (-(1/2+s)) a := by
  obtain ⟨B,hb,h⟩ := shape_bdd s
  refine ⟨2*B,by positivity,fun N a k ha hk => ?_⟩
  rw [freeze_div ha hk,norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum
    (fun d (_ : d ∈ k.divisors) => h N (2*log d) (log a)))) (by norm_num : (0:ℝ)≤2)).trans_eq
  rw [sum_const,nsmul_eq_mul,ep,neg_mul,sub_eq_add_neg,Real.exp_add]
  ring

theorem home_bound (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, ∀ n : ℕ,
      ‖home N n‖ ≤ C * n.divisors.card * exp (s * log N) * ep (-(1/2+s)) n := by
  obtain ⟨C,hc,h⟩ := freeze_bound s
  refine ⟨C,hc,fun N n => ?_⟩
  rcases eq_zero_or_pos n with rfl|hn
  · simp
  rw [← freeze_self]
  exact h N n n hn hn

theorem freeze_gap :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, ∀ a n : ℕ, 0 < a → a ≤ 2*n →
      ‖home N n - freeze N a n‖ ≤
        C * n.divisors.card * exp (log N/8) * baseSize a * (|(n:ℝ)-a|/a) := by
  obtain ⟨B,hb,h⟩ := shape_gap
  refine ⟨2*B,by positivity,fun N a n ha hn => ?_⟩
  have np : 0<n := by omega
  have le : (a:ℝ)/2 ≤ n := by
    have e : (a:ℝ) ≤ 2*n := by exact_mod_cast hn
    linarith
  rw [← freeze_self,freeze_div np np,freeze_div ha np,← mul_sub,
    ← sum_sub_distrib,norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum
    (fun d (_ : d ∈ n.divisors) => h N (2*log d) a n (by positivity) le)))
    (by norm_num : (0:ℝ)≤2)).trans_eq
  rw [sum_const,nsmul_eq_mul,baseSize,ep,sub_eq_add_neg (log N/8),Real.exp_add,
    show -(5*log a/8) = -(5/8)*log a by ring]
  ring

end
end YoungWu.Band.Split
end

-- RSLocal
section
open Real Finset
namespace YoungWu.Band.Split
noncomputable section

def branch (b : Bool) (X : ℝ) (m : ℕ) :=
  if b then row 0 X m - row 1 X m else row 0 X m + row 1 X m

@[simp] theorem branch_zero (b : Bool) (X : ℝ) : branch b X 0 = 0 := by simp [branch]

theorem branch_le (b : Bool) (X : ℝ) (m : ℕ) :
    ‖branch b X m‖ ≤ ‖row 0 X m‖ + ‖row 1 X m‖ := by
  unfold branch
  split
  · exact norm_sub_le ..
  · exact norm_add_le ..

theorem branch_sum (b : Bool) {X : ℝ} (hx : 0 < X) : Summable (branch b X) := by
  exact ((row_summable 0 hx).norm.add (row_summable 1 hx).norm).of_norm_bounded
    (branch_le b X)

theorem shortSize_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Bool, ∀ X : ℝ, 0 < X →
    ∀ m, ‖branch b X m‖ ≤ C * X * shortSize m := by
  obtain ⟨A,ha,h⟩ := count_small
  have h0 := majorD_nonneg 0
  have h1 := majorD_nonneg 1
  refine ⟨(majorD 0 + majorD 1)*A,by positivity,fun b X hx m => ?_⟩
  have hm := shortSize_pos m
  rcases eq_zero_or_pos m with rfl|mp
  · rw [branch_zero,norm_zero];positivity
  have de : damp m ≤ A*shortSize m := by
    rw [damp,mass_ep mp]
    apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h m) (ep_pos _ _).le) (Nat.cast_nonneg m)).trans_eq
    have e : (m:ℝ)⁻¹ = exp (-log m) := by rw [Real.exp_neg,exp_log (by positivity)]
    rw [div_eq_mul_inv,e,small,shortSize,ep,ep,ep,mul_assoc A,mul_assoc A,
      ← Real.exp_add,← Real.exp_add]
    congr 2
    ring
  apply ((branch_le b X m).trans (add_le_add (row_bound 0 hx m) (row_bound 1 hx m))).trans
  rw [← add_mul,← add_mul]
  exact (mul_le_mul_of_nonneg_left de (by positivity)).trans_eq (by ring)

theorem freeze_size :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, ∀ a k : ℕ, 0 < a → 0 < k →
      ‖freeze N a k‖ ≤ C * exp (log N / 8) * (small k * baseSize a) := by
  obtain ⟨A,ha,h⟩ := count_small
  obtain ⟨B,hb,f⟩ := freeze_bound (1/8)
  refine ⟨B*A,by positivity,fun N a k ap kp => ?_⟩
  have h' := f N a k ap kp
  rw [show -(1/2+1/8:ℝ) = -(5/8) by norm_num,show (1:ℝ)/8*log N=log N/8 by ring] at h'
  apply h'.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h k) hb) (exp_pos _).le) (ep_pos _ _).le).trans_eq
  unfold baseSize
  ring

theorem near_size :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, ∀ a n m : ℕ, 0 < a → a ≤ 2*n → |(n:ℝ)-a| = m →
      ‖home N n - freeze N a n‖ ≤
        C * exp (log N / 8) * (small n * baseSize a * ((m:ℝ)/a)) := by
  obtain ⟨A,ha,h⟩ := count_small
  obtain ⟨B,hb,f⟩ := freeze_gap
  refine ⟨B*A,by positivity,fun N a n m ap hn e => ?_⟩
  have g := f N a n ap hn
  rw [e] at g
  apply g.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h n) hb) (exp_pos _).le)
    (baseSize_pos _).le) (by positivity)).trans_eq
  ring

theorem self_size :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, ∀ n : ℕ,
      ‖home N n‖ ≤ C * exp (-(7/8)*log N) * (small n * ep (3/8) n) := by
  obtain ⟨A,ha,h⟩ := count_small
  obtain ⟨B,hb,f⟩ := home_bound (-(7/8))
  refine ⟨B*A,by positivity,fun N n => ?_⟩
  have g := f N n
  rw [show -(1/2+ -(7/8):ℝ)=3/8 by norm_num] at g
  apply g.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h n) hb) (exp_pos _).le) (ep_pos _ _).le).trans_eq
  ring

theorem cut_card (a : ℕ) : ((cut a).card:ℝ) ≤ √2 * √(a:ℝ) := by
  rw [cut,Nat.card_Icc,Nat.add_sub_cancel,← sqrt_mul (by norm_num)]
  exact Nat.floor_le (by positivity)

theorem freeze_all :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, ∀ a k : ℕ, 0 < a →
      ‖freeze N a k‖ ≤ C * exp (2 * log N) * ep (-2) a := by
  obtain ⟨B,hb,h⟩ := shape_bdd 2
  refine ⟨2*√2*B,by positivity,fun N a k ap => ?_⟩
  have u : ∀ d ∈ cut a, ‖if d ∣ k then shaped N a d else 0‖ ≤
      B * exp (2 * log N - (1/2+2)*log a) := by
    intro d _
    split
    · exact h _ _ _
    · rw [norm_zero];positivity
  rw [freeze,norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum u))
    (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cut_card a) (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [sqrt_ep ap,ep,ep]
  have q : exp ((1/2)*log a) * exp (2 * log N - (1/2+2)*log a) =
      exp (2*log N) * exp (-2*log a) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  linear_combination 2 * √2 * B * q

end
end YoungWu.Band.Split
end

-- RSPrincipal
section
open Complex MeasureTheory
namespace YoungWu.Band.Split

noncomputable section

def cost (K H : ℝ → ℂ) := ‖c‖ * ∫ t : ℝ, ‖K t‖ * ‖H t‖

theorem cost_nonneg (K H : ℝ → ℂ) : 0 ≤ cost K H :=
  mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => by positivity)

theorem cost_bound (K H : ℝ → ℂ) {X : ℝ} (hx : 0 < X) :
    ‖c * ∫ t, YoungWu.ReciprocityPositive.weightedLine K H X t‖ ≤ cost K H * X := by
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)).trans_eq
  simp only [cost,YoungWu.ReciprocityPositive.weightedLine,norm_mul,norm_cpow_eq_rpow_re_of_pos hx,re_line,Real.rpow_one]
  simp_rw [mul_right_comm _ X (‖H _‖),integral_mul_const,mul_assoc]

theorem class_linear (κ : ℕ) (hk : κ ≤ 1) (q : ℕ) [NeZero q] (r : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 < X → ‖reciprocityFourthClass κ q r X‖ ≤ C*X := by
  let K := reciprocityFourthKernel κ
  let H := fun t => progressionEst q r (argLine t)
  refine ⟨cost K H,cost_nonneg _ _,fun X hx => ?_⟩
  rw [← (YoungWu.ReciprocityPositive.input_eval (q:=q) hk r hx).2]
  exact cost_bound K H hx

theorem dual_reciprocal :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 < X → ‖reciprocityPositiveSum 1 0 X‖ ≤ C*X⁻¹ := by
  let K := reciprocityPositiveKernel
  let H := fun t => estDualSum (0:ZMod 1) 1 (argLine t)
  refine ⟨cost K H,cost_nonneg _ _,fun X hx => ?_⟩
  rw [reciprocityPositiveSum,Nat.divisors_one,Finset.sum_singleton,Nat.cast_one,
    inv_one,one_mul,← (YoungWu.ReciprocityPositive.dual_eval 0 hx 1 one_pos).2]
  simp only [YoungWu.ReciprocityPositive.dualLine,dite_eq_right one_ne_zero,Int.cast_zero,Nat.cast_one,one_pow,one_div]
  exact cost_bound K H (inv_pos.mpr hx)

theorem class_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 < X → ‖reciprocityFourthClass 0 1 0 X‖ ≤ C := by
  obtain ⟨A,ha,f⟩ := class_linear 0 (by decide) 1 0
  obtain ⟨B,hb,g⟩ := dual_reciprocal
  let v := reciprocityFourthEntire 1 0 (1/2)
  refine ⟨A+‖v‖+B,by positivity,fun X hx => ?_⟩
  rcases le_total X 1 with h|h
  · exact (f X hx).trans (by nlinarith [norm_nonneg v])
  have e := reciprocity_fourth_positive (q:=1) 0 hx
  simp only [reciprocityFourthPhysical,neg_zero,sub_self,add_zero,← two_mul] at e
  have h1 := norm_sub_le v (reciprocityPositiveSum 1 0 X)
  have ev : v - reciprocityPositiveSum 1 0 X = 2 * reciprocityFourthClass 0 1 0 X :=
    sub_eq_of_eq_add e.symm
  rw [ev,norm_mul,Complex.norm_ofNat] at h1
  have h2 := (g X hx).trans (mul_le_of_le_one_right hb (inv_le_one_of_one_le₀ h))
  linarith [norm_nonneg (reciprocityFourthClass 0 1 0 X)]

end
end YoungWu.Band.Split
end

-- RSUnit
section
open MeasureTheory
namespace YoungWu.Band.Split
noncomputable section

def onUnit {E : Type} [Zero E] (p : ℕ) (f : ℕ → E) (m : ℕ) : E :=
  if p ∣ m then 0 else f m

def blocked (p : ℕ) (f : ℕ → ℂ) (m : ℕ) : ℂ :=
  if p ∣ m then f m else 0

def residueCost (κ : ℕ) := majorD κ * ∑' n, damp n

theorem residueCost_nonneg (κ : ℕ) : 0 ≤ residueCost κ :=
  mul_nonneg (majorD_nonneg _) (tsum_nonneg damp_nonneg)

theorem blocked_sum (p : ℕ) {f : ℕ → ℂ} (h : Summable f) :
    Summable (blocked p f) := by
  apply (h.indicator {m | p ∣ m}).congr
  intro m
  by_cases he : p ∣ m <;> simp [Set.indicator,blocked,he]

theorem unit_sum (p : ℕ) {f : ℕ → ℂ} (h : Summable f) :
    Summable (onUnit p f) := by
  apply (h.sub (blocked_sum p h)).congr
  intro n
  simp only [Pi.sub_apply,blocked,onUnit]
  split <;> simp

theorem blocked_norm {p : ℕ} (hp : 0 < p) (κ : ℕ) {X : ℝ} (hx : 0 < X) :
    (∑' m, ‖blocked p (row κ X) m‖) ≤ residueCost κ * X * damp p := by
  have hi : Function.Injective (fun n : ℕ => p*n) := fun a b h => Nat.eq_of_mul_eq_mul_left hp h
  have hs : Function.support (fun m => ‖blocked p (row κ X) m‖) ⊆
      Set.range (fun n : ℕ => p*n) := by
    intro m hm
    have hm' : ‖blocked p (row κ X) m‖ ≠ 0 := hm
    by_cases hd : p ∣ m
    · obtain ⟨n,rfl⟩ := hd
      exact ⟨n,rfl⟩
    · simp [blocked,hd] at hm'
  rw [← hi.tsum_eq hs]
  have hg := ((blocked_sum p (row_summable κ hx)).norm.comp_injective hi)
  have hc := majorD_nonneg κ
  apply (hg.tsum_le_tsum _ (damp_summable.mul_left (majorD κ * X * damp p))).trans_eq
  · rw [tsum_mul_left,residueCost]
    ring
  · intro n
    dsimp only [Function.comp_apply,blocked]
    rw [ite_eq_left (dvd_mul_right _ _)]
    apply (row_bound κ hx _).trans
    rw [mul_assoc _ (damp p)]
    exact mul_le_mul_of_nonneg_left (damp_mul ..) (by positivity)

theorem unit_principal :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, p.Prime → ∀ X : ℝ, 0 < X → X ≤ p →
      ‖∑' m, onUnit p (row 0 X) m‖ ≤ C := by
  obtain ⟨A,ha,f⟩ := class_bounded
  have hc := residueCost_nonneg 0
  refine ⟨A+residueCost 0 * 2,by positivity,fun p hp X hx hxp => ?_⟩
  have hu : onUnit p (row 0 X) = row 0 X - blocked p (row 0 X) := by
    funext m
    simp only [Pi.sub_apply,blocked,onUnit]
    split <;> simp
  have hf : HasSum (row 0 X) (reciprocityFourthClass 0 1 0 X) := by
    apply (class_series 0 1 0 hx).congr_fun
    intro m
    rw [ite_eq_left (Subsingleton.elim (m:ZMod 1) ((0:ℤ):ZMod 1))]
  have hb := blocked_sum p hf.summable
  simp only [hu,Pi.sub_apply,hf.summable.tsum_sub hb,hf.tsum_eq]
  refine (norm_sub_le ..).trans (add_le_add (f X hx) ((norm_tsum_le_tsum_norm hb.norm).trans
    ((blocked_norm hp.pos 0 hx).trans ?_)))
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have ps : 1 ≤ Real.sqrt (p:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)
  rw [damp_prime hp,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  calc
    _ ≤ (p:ℝ) * (2 / Real.sqrt p / p) := by gcongr
    _ = 2 / Real.sqrt p := by field_simp
    _ ≤ 2 := div_le_self (by norm_num) ps

end
end YoungWu.Band.Split
end

-- RSError
section
open Real
namespace YoungWu.Band.Split
noncomputable section

def atScale (X N : ℝ) (a j : ℕ) := X * exp (log N/8) * off a * bill j

theorem atScale_nonneg {X : ℝ} (hx : 0 < X) (N : ℝ) (a j : ℕ) :
    0 ≤ atScale X N a j := by
  unfold atScale
  have ho := off_pos a
  have hj := bill_pos j
  positivity

theorem price_product {A B X N U : ℝ} {v z : ℂ} {a j m : ℕ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hx : 0 < X)
    (h : ‖v‖ ≤ A * exp (log N / 8) * U)
    (g : ‖z‖ ≤ B * X * shortSize m)
    (q : U * shortSize m ≤ exp 4 * off a * bill j) :
    ‖v * z‖ ≤ (A*B*exp 4) * atScale X N a j := by
  rw [norm_mul]
  apply (mul_le_mul h g (norm_nonneg _) ((norm_nonneg _).trans h)).trans
  calc
    _ = (A*exp (log N/8)*(B*X))*(U * shortSize m) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left q (by positivity)).trans_eq (by unfold atScale;ring)

structure LocalCost (C : ℝ) : Prop where
  pos : 0 ≤ C
  near : ∀ (X N : ℝ) (b : Bool) (a n m : ℕ), 0 < X → 0 < a → 0 < m →
    a ≤ 2*n → n ≤ 2*a → m ≤ a → |(n:ℝ)-a| = m →
    ‖(home N n - freeze N a n) * branch b X m‖ ≤ C * atScale X N a m
  far : ∀ (X N : ℝ) (b : Bool) (a n k m : ℕ), 0 < X → 0 < a → 0 < m → 0 < k →
    a ≤ 2*m → k ≤ 3*m → a ≤ n →
    ‖freeze N n k * branch b X m‖ ≤ C * atScale X N a m
  rev : ∀ (X N : ℝ) (b : Bool) (a n m : ℕ), 0 < X → 0 < a → 0 < m → 0 < n →
    a ≤ 2*m → n ≤ m →
    ‖home N n * branch b X m‖ ≤ C * atScale X N a n
  diag : ∀ (X N : ℝ) (b : Bool) (n : ℕ), 0 < X →
    ‖home N n * branch b X n‖ ≤ C * (X*exp (-(7/8)*log N)) * bill n

set_option maxHeartbeats 600000 in
theorem local_cost : ∃ C : ℝ, LocalCost C := by
  obtain ⟨D,hd,d⟩ := shortSize_bound
  obtain ⟨A,ha,f⟩ := freeze_size
  obtain ⟨B,hb,g⟩ := near_size
  obtain ⟨E,he,l⟩ := self_size
  let C := A*D*exp 4 + B*D*exp 4 + E*D
  have t1 : A*D*exp 4 ≤ C := by
    unfold C
    linarith [show 0 ≤ B*D*exp 4 by positivity,show 0 ≤ E*D by positivity]
  have t2 : B*D*exp 4 ≤ C := by
    unfold C
    linarith [show 0 ≤ A*D*exp 4 by positivity,show 0 ≤ E*D by positivity]
  have t3 : E*D ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C,by unfold C;positivity,?_,?_,?_,?_⟩
  · intro X N b a n m hx ap mp lo hi ma eq
    exact (price_product hb hd hx (g N a n m ap lo eq) (d b X hx m)
      (near_price ap (by omega) mp hi ma)).trans
        (mul_le_mul_of_nonneg_right t2 (atScale_nonneg hx ..))
  · intro X N b a n k m hx ap mp kp am km an
    exact (price_product ha hd hx (f N n k (ap.trans_le an) kp) (d b X hx m)
      (far_price ap mp kp am km an)).trans
        (mul_le_mul_of_nonneg_right t1 (atScale_nonneg hx ..))
  · intro X N b a n m hx ap mp np am nm
    rw [← freeze_self]
    exact (price_product ha hd hx (f N n n np np) (d b X hx m)
      (inverse_price ap np mp am nm)).trans
        (mul_le_mul_of_nonneg_right t1 (atScale_nonneg hx ..))
  · intro X N b n hx
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t3
      (by positivity)) (bill_pos n).le)
    rcases eq_zero_or_pos n with rfl|np
    · rw [branch_zero,mul_zero,norm_zero]
      have := bill_pos 0
      positivity
    rw [norm_mul]
    have u := l N n
    apply (mul_le_mul u (d b X hx n) (norm_nonneg _) ((norm_nonneg _).trans u)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (equal_price np)
      (by positivity : 0 ≤ E*D*(X*exp (-(7/8)*log N))))
    exact le_of_eq (by ring)

def signal (b : Bool) (a m : ℕ) := if b then a-m else a+m
def residue (b : Bool) (a m : ℕ) := if b then Nat.dist a m else a+m

def reflectBill (a m : ℕ) := if m ≤ a then bill (a-m) else 0

theorem reflectBill_nonneg (a m : ℕ) : 0 ≤ reflectBill a m := by
  unfold reflectBill;split
  · exact (bill_pos _).le
  · exact le_rfl

def localDiff (p : ℕ) (N X : ℝ) (b : Bool) (a m : ℕ) :=
  (home N (signal b a m) - freeze N a (residue b a m)) * onUnit p (branch b X) m

set_option maxHeartbeats 600000 in
theorem LocalCost.diff_bound {C : ℝ} (hc : LocalCost C)
    {p a : ℕ} (ha : p ∣ a) (ap : 0 < a) {X : ℝ} (hx : 0 < X)
    (N : ℝ) (b : Bool) (m : ℕ) :
    ‖localDiff p N X b a m‖ ≤
      2*C*(X*exp (log N/8)*off a) * (bill m + reflectBill a m) := by
  have cp := hc.pos
  have op := off_pos a
  have bp := bill_pos m
  have rb := reflectBill_nonneg a m
  have h1 : C * atScale X N a m + C * atScale X N a m ≤
      2*C*(X*exp (log N/8)*off a) * (bill m + reflectBill a m) := by
    rw [mul_add]
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_of_eq (by unfold atScale;ring)
  rw [localDiff,onUnit]
  split
  · rw [mul_zero,norm_zero];positivity
  rename_i hm
  have mp : 0 < m := Nat.pos_of_ne_zero (by rintro rfl;exact hm (dvd_zero _))
  have ma : m ≠ a := by rintro rfl;exact hm ha
  by_cases near : 2*m ≤ a
  · have e : signal b a m = residue b a m ∧ a ≤ 2*signal b a m ∧
        signal b a m ≤ 2*a ∧ |(signal b a m:ℝ)-a| = m := by
      cases b
      · change a+m = a+m ∧ a ≤ 2*(a+m) ∧ a+m ≤ 2*a ∧ |((a+m:ℕ):ℝ)-a| = m
        refine ⟨rfl,by omega,by omega,?_⟩
        rw [Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
      · change a-m = Nat.dist a m ∧ a ≤ 2*(a-m) ∧ a-m ≤ 2*a ∧ |((a-m:ℕ):ℝ)-a| = m
        refine ⟨by unfold Nat.dist;omega,by omega,by omega,?_⟩
        rw [Nat.cast_sub (show m≤a by omega),show (a:ℝ)-m-a = -(m:ℝ) by ring,
          abs_neg,abs_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
    rw [← e.1]
    exact (hc.near X N b a _ m hx ap mp e.2.1 e.2.2.1 (by omega) e.2.2.2).trans
      ((le_add_of_nonneg_right (mul_nonneg cp (atScale_nonneg hx ..))).trans h1)
  have am : a ≤ 2*m := by omega
  have k : 0 < residue b a m ∧ residue b a m ≤ 3*m := by
    cases b <;> simp only [residue,Nat.dist,Bool.false_eq_true,ite_false,ite_true] <;> omega
  rw [sub_mul]
  apply (norm_sub_le ..).trans
  apply (add_le_add (le_refl _) (hc.far X N b a a _ m hx ap mp k.1 am k.2 le_rfl)).trans
  cases b
  · simp only [signal,Bool.false_eq_true,ite_false]
    rw [← freeze_self]
    exact (add_le_add_left (hc.far X N false a (a+m) (a+m) m hx ap mp
      (by omega) am (by omega) (by omega)) _).trans h1
  · simp only [signal,ite_true]
    rcases le_or_gt a m with h|h
    · rw [Nat.sub_eq_zero_of_le h,home_zero,zero_mul,norm_zero]
      exact (add_le_add_left (mul_nonneg cp (atScale_nonneg hx ..)) _).trans h1
    · apply (add_le_add_left (hc.rev X N true a (a-m) m hx ap mp (by omega)
        am (by omega)) _).trans
      rw [reflectBill,ite_eq_left h.le]
      have v := bill_pos (a-m)
      unfold atScale
      linarith only [show 0 ≤ C * (X*exp (log N/8)*off a)*(bill m+bill (a-m)) by positivity]

end
end YoungWu.Band.Split
end

-- RSRotate
section
open MeasureTheory Complex Set
namespace YoungWu.Band.Split

noncomputable section

theorem rotate (f : ℝ × ℝ → ℂ) (h : Integrable f (volume.prod volume)) :
    (∫ s : ℝ, ∫ t : ℝ, f (t-s,t+s)) =
      (2:ℂ)⁻¹ * ∫ z, f z ∂(volume.prod volume) := by
  have eq (s : ℝ) : (∫ t : ℝ, f (t-s,t+s)) = ∫ u : ℝ, f (u,u+2*s) := by
    rw [← integral_add_right_eq_self (fun t : ℝ => f (t-s,t+s)) s]
    simp only [add_sub_cancel_right, add_assoc, two_mul]
  simp_rw [eq]
  have mp : MeasurePreserving (fun z : ℝ × ℝ => (z.1,z.1+z.2))
      (volume.prod volume) (volume.prod volume) := measurePreserving_prod_add _ _
  have hi : Integrable (fun z : ℝ × ℝ => f (z.1,z.1+z.2))
      (volume.prod volume) := mp.integrable_comp_of_integrable h
  rw [Measure.integral_comp_mul_left (fun x : ℝ => ∫ u : ℝ, f (u,u+x)) 2,
      abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹), Complex.real_smul,ofReal_inv,ofReal_ofNat,
      ← integral_prod_symm _ hi,integral_prod _ hi,integral_prod _ h]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  exact integral_add_left_eq_self (fun x => f (u,x)) u

def wave (t x : ℝ) : ℂ := exp (line t * x)
def transform (A : ℝ → ℂ) (x : ℝ) : ℂ := ∫ t : ℝ, A t * wave t x

def cell (A B : ℝ → ℂ) (f g : ℝ → ℝ) (z : ℝ × ℝ) (x : ℝ) : ℂ :=
  A z.1 * wave z.1 (f x) * (B z.2 * wave z.2 (g x))

def slab (A B : ℝ → ℂ) (f g : ℝ → ℝ) (S : Set ℝ) (z : ℝ × ℝ) : ℂ :=
  ∫ x in S, cell A B f g z x

variable {A B : ℝ → ℂ} {f g : ℝ → ℝ} {S : Set ℝ}

theorem wave_norm (t x : ℝ) : ‖wave t x‖ = Real.exp x := by
  simp [wave,Complex.norm_exp]

theorem cell_integrable (ha : Integrable A) (hb : Integrable B)
    (hf : Continuous f) (hg : Continuous g)
    (he : IntegrableOn (fun x => Real.exp (f x + g x)) S) :
    Integrable (Function.uncurry (cell A B f g))
      ((volume.prod volume).prod (volume.restrict S)) := by
  have hc : Continuous (fun w : (ℝ × ℝ) × ℝ =>
      wave w.1.1 (f w.2) * wave w.1.2 (g w.2)) := by
    unfold wave line
    fun_prop
  have hd := (ha.mul_prod hb).norm.mul_prod he
  refine hd.mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
  · have h := (ha.mul_prod hb).aestronglyMeasurable.comp_fst
      (ν:= volume.restrict S) |>.mul hc.aestronglyMeasurable
    convert h using 1
    funext w
    simp only [Function.uncurry,cell,Pi.mul_apply]
    ring
  · simp only [Function.uncurry,cell,norm_mul,wave_norm,Real.exp_add]
    exact le_of_eq (by ring)

theorem split_slab (ha : Integrable A) (hb : Integrable B)
    (hf : Continuous f) (hg : Continuous g)
    (he : IntegrableOn (fun x => Real.exp (f x + g x)) S) :
    Integrable (slab A B f g S) (volume.prod volume) ∧
    IntegrableOn (fun x => transform A (f x) * transform B (g x)) S ∧
    (∫ z, slab A B f g S z ∂(volume.prod volume)) =
      ∫ x in S, transform A (f x) * transform B (g x) := by
  have h := cell_integrable ha hb hf hg he
  have e (x : ℝ) : (∫ z, cell A B f g z x ∂(volume.prod volume)) =
      transform A (f x) * transform B (g x) :=
    integral_prod_mul (fun t => A t * wave t (f x)) (fun u => B u * wave u (g x))
  refine ⟨h.integral_prod_left,?_,?_⟩
  · simp_rw [← e]
    exact h.integral_prod_right
  · simp_rw [← e]
    exact integral_integral_swap h

end
end YoungWu.Band.Split
end

-- RSSlab
section
open MeasureTheory Complex Set
namespace YoungWu.Band.Split

noncomputable section

def front (A B : ℝ → ℂ) (a b : ℝ) :=
  slab A B (fun y => -y) (fun y => y) (Ioc a b)

def back (A B : ℝ → ℂ) (b : ℝ) :=
  slab A B (fun y => y-2*b) (fun y => y) (Iic b)

def total (A B : ℝ → ℂ) (a b : ℝ) (z : ℝ × ℝ) :=
  front A B a b z - back A B b z + back A B a z

def endpoint (f g : ℝ → ℂ) (b : ℝ) : ℂ :=
  ∫ y in Iic b, f (y-2*b) * g y

def difference (f g : ℝ → ℂ) (a b : ℝ) : ℂ :=
  (∫ y in Ioc a b, f (-y) * g y) - endpoint f g b + endpoint f g a

variable {A B : ℝ → ℂ} {a b : ℝ}

theorem front_eval (A B : ℝ → ℂ) (hab : a ≤ b) {i j : ℝ} (hne : line j - line i ≠ 0) :
    front A B a b (i,j) = A i * B j *
      ((exp ((line j-line i)*b) - exp ((line j-line i)*a)) / (line j-line i)) := by
  rw [← integral_exp_mul_complex hne, intervalIntegral.integral_of_le hab,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  simp only [cell,wave,ofReal_neg,sub_mul,mul_neg]
  rw [sub_eq_add_neg,Complex.exp_add]
  ring

theorem back_eval (A B : ℝ → ℂ) (b i j : ℝ) :
    back A B b (i,j) =
      A i * B j * (exp ((line j-line i)*b) / (line j+line i)) := by
  have hp : 0 < (line j + line i).re := by simp
  have e : exp ((line j-line i)*b) =
      exp (-(line i * (2*b))) * exp ((line j+line i)*b) := by
    rw [← exp_add]
    congr 1
    ring
  rw [e,mul_div_assoc,← integral_exp_mul_complex_Iic hp,← integral_const_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun x _ => ?_
  simp only [cell,wave,ofReal_sub,ofReal_mul,ofReal_ofNat,mul_sub,add_mul]
  rw [sub_eq_add_neg,Complex.exp_add,Complex.exp_add]
  ring

theorem front_ok (ha : Integrable A) (hb : Integrable B) (a b : ℝ) :
    Integrable (front A B a b) (volume.prod volume) ∧
    (∫ z, front A B a b z ∂(volume.prod volume)) =
      ∫ y in Ioc a b, transform A (-y) * transform B y := by
  have he : IntegrableOn (fun y : ℝ => Real.exp (-y+y)) (Ioc a b) :=
    (show Continuous (fun y : ℝ => Real.exp (-y+y)) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have h := split_slab ha hb (f:=fun y => -y) (g:=fun y => y) (by fun_prop) (by fun_prop) he
  exact ⟨h.1,h.2.2⟩

theorem back_ok (ha : Integrable A) (hb : Integrable B) (b : ℝ) :
    Integrable (back A B b) (volume.prod volume) ∧
    (∫ z, back A B b z ∂(volume.prod volume)) = endpoint (transform A) (transform B) b := by
  have he : IntegrableOn (fun y : ℝ => Real.exp (y-2*b+y)) (Iic b) := by
    have h := (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 2) b).mul_const
      (Real.exp (-(2*b)))
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  have h := split_slab ha hb (f:=fun y => y-2*b) (g:=fun y => y)
    (by fun_prop) (by fun_prop) he
  exact ⟨h.1,h.2.2⟩

theorem rotate_total (ha : Integrable A) (hb : Integrable B) (a b : ℝ) :
    (∫ s : ℝ, ∫ t : ℝ, total A B a b (t-s,t+s)) =
      (2:ℂ)⁻¹ * difference (transform A) (transform B) a b := by
  obtain ⟨h,e⟩ := front_ok ha hb a b
  obtain ⟨l,m⟩ := back_ok ha hb a
  obtain ⟨r,n⟩ := back_ok ha hb b
  rw [rotate (total A B a b) ((h.sub r).add l)]
  unfold total difference
  have hr : Integrable (fun z => front A B a b z - back A B b z) (volume.prod volume) := h.sub r
  rw [integral_add hr l,integral_sub h r,e,m,n]

theorem total_eval (A B : ℝ → ℂ) (hab : a ≤ b) {i j : ℝ} (hne : line j-line i ≠ 0) :
    total A B a b (i,j) = A i * B j *
      ((exp ((line j-line i)*b)-exp ((line j-line i)*a)) *
        (2*line i) / ((line j-line i)*(line j+line i))) := by
  have hp : line j+line i ≠ 0 := fun e => by
    have z := congrArg Complex.re e
    simp at z
  rw [total,front_eval A B hab hne,back_eval,back_eval]
  field_simp
  ring

end
end YoungWu.Band.Split
end

-- RSFold
section
open Complex MeasureTheory Set
namespace YoungWu.Band.Split
noncomputable section

variable {p n m T U : ℝ} {κ : ℕ}

theorem rotated_entry (hp : 0 < p) (hn : 0 < n) (hm : 0 < m) (ht : 0 < T)
    (htu : T ≤ U) (κ : ℕ) {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    c * (window T U (vertical 0 s) * (((n:ℂ)/m)^(-vertical 0 s)) *
      (c * (fourthKernel κ (vertical 0 s) t * ((↑(n*m/p^2):ℂ)^(-line t))))) =
      2 * total (short κ p m) (long p n) (Real.log T) (Real.log U) (t-s,t+s) := by
  have h1 : line (t-s) = line t - vertical 0 s := by simp [line,vertical];ring
  have h2 : line (t+s) = line t + vertical 0 s := by simp [line,vertical];ring
  have add : line (t+s) + line (t-s) = 2 * line t := by rw [h1,h2];ring
  have sub : line (t+s) - line (t-s) = 2 * vertical 0 s := by rw [h1,h2];ring
  have nz : vertical 0 s ≠ 0 := by
    intro e
    exact hs (by simpa using congrArg Complex.im e)
  have nsub : line (t+s) - line (t-s) ≠ 0 := by rw [sub];exact mul_ne_zero two_ne_zero nz
  have hlog := Real.log_le_log ht htu
  rw [total_eval _ _ hlog nsub, short,long,← coeff_line,sub,add]
  have q := split_exponential hp hn hm s t
  rw [show c * (window T U (vertical 0 s) * (((n:ℂ)/m)^(-vertical 0 s)) *
        (c * (fourthKernel κ (vertical 0 s) t * ((↑(n*m/p^2):ℂ)^(-line t))))) =
        c^2 * window T U (vertical 0 s) * fourthKernel κ (vertical 0 s) t *
          (((n:ℂ)/m)^(-vertical 0 s) * ((↑(n*m/p^2):ℂ)^(-line t))) by ring,
      q,window_exp ht (ht.trans_le htu)]
  rw [fourthKernel,fourth,← h1,← h2]
  have ht0 := line_ne_zero t
  have hts := line_ne_zero (t-s)
  field_simp

theorem folded_eq (hp : 0 < p) (hn : 0 < n) (hm : 0 < m) (ht : 0 < T)
    (htu : T ≤ U) (hk : κ ≤ 1) :
    folded κ T U p n m =
      difference (transform (short κ p m)) (transform (long p n)) (Real.log T) (Real.log U) := by
  have h := rotate_total (short_integrable hk p m) (long_integrable p n) (Real.log T) (Real.log U)
  have ae0 : ∀ᵐ s : ℝ, s ≠ 0 := by rw [ae_iff];simp
  let V := total (short κ p m) (long p n) (Real.log T) (Real.log U)
  calc
    _ = 2 * ∫ s : ℝ, ∫ t : ℝ, V (t-s,t+s) := by
      rw [folded,← integral_const_mul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae0] with s hs
      rw [fourthMellin,← integral_const_mul,← integral_const_mul,← integral_const_mul,
        ← integral_const_mul]
      exact integral_congr_ae (.of_forall (rotated_entry hp hn hm ht htu κ hs))
    _ = _ := by
      unfold V
      rw [h,mul_inv_cancel_left₀ two_ne_zero]

theorem transform_long (p n y : ℝ) :
    transform (long p n) y = density (y + (Real.log p - Real.log n)) := by
  rw [transform,density,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [long,wave,ofReal_add,mul_add,exp_add]
  ring

theorem transform_short (hp : 0 < p) (hm : 0 < m) (κ : ℕ) (y : ℝ) :
    transform (short κ p m) y =
      reciprocityFourthMellin κ (m / (p * Real.exp y)) := by
  rw [transform,reciprocityFourthMellin,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [short,wave]
  rw [pos_cpow (by positivity : 0 < m / (p * Real.exp y)),
    Real.log_div hm.ne' (by positivity),Real.log_mul hp.ne' (Real.exp_pos _).ne',
    Real.log_exp]
  rw [mul_assoc (c * reciprocityFourthKernel κ t),← exp_add]
  have e : line t * ↑(Real.log p - Real.log m) + line t * y =
      -line t * ↑(Real.log m - (Real.log p + y)) := by
    push_cast
    ring
  rw [e,mul_assoc c]
  rfl

end
end YoungWu.Band.Split
end

-- RSTerm
section
open MeasureTheory Complex Set
namespace YoungWu.Band.Split
noncomputable section

theorem transform_cont {A : ℝ → ℂ} (ha : Integrable A) : Continuous (transform A) := by
  let F := fun (y t : ℝ) => A t * exp ((line t-1)*y)
  have h : Continuous (fun y => ∫ t, F y t) := by
    refine continuous_of_dominated (bound:=fun t => ‖A t‖) ?_ ?_ ha.norm ?_
    · intro y
      have hc : Continuous (fun t => exp ((line t-1)*y)) := by unfold line;fun_prop
      exact ha.aestronglyMeasurable.mul hc.aestronglyMeasurable
    · intro y
      exact .of_forall fun t => by simp [F,norm_exp]
    · exact .of_forall fun t => by unfold F;fun_prop
  have e : transform A = fun y => (∫ t, F y t) * exp y := by
    funext y
    rw [transform,← integral_mul_const]
    apply integral_congr_ae
    exact .of_forall fun t => by
      simp only [wave,F,mul_assoc,← exp_add,sub_mul,one_mul,sub_add_cancel]
  rw [e]
  exact h.mul (by fun_prop)

def heavy (p y : ℝ) (n : ℕ) : ℂ :=
  (mass n:ℂ) * density (y + (Real.log p - Real.log n))

def oneTerm (κ : ℕ) (p x y : ℝ) (v : ℕ × ℕ) :=
  heavy p y v.1 * row κ (p*Real.exp x) v.2

@[simp] theorem heavy_zero (p y : ℝ) : heavy p y 0 = 0 := by simp [heavy]

theorem oneTerm_repr {p : ℝ} (hp : 0 < p) (κ : ℕ) (x y : ℝ) (n m : ℕ) :
    oneTerm κ p x y (n,m) = (mass n:ℂ) * (mass m:ℂ) *
      (transform (short κ p m) x * transform (long p n) y) := by
  rcases eq_or_ne m 0 with rfl|hm
  · simp [oneTerm]
  rw [oneTerm,heavy,row,transform_short hp (by positivity : 0<(m:ℝ)),transform_long]
  ring

theorem oneTerm_cont {p : ℝ} (hp : 0 < p) {κ : ℕ} (hk : κ ≤ 1)
    {f : ℝ → ℝ} (hf : Continuous f) (v : ℕ × ℕ) :
    Continuous (fun y => oneTerm κ p (f y) y v) := by
  rcases v with ⟨n,m⟩
  simp_rw [oneTerm_repr hp]
  exact continuous_const.mul (((transform_cont (short_integrable hk p m)).comp hf).mul
    (transform_cont (long_integrable p n)))

theorem heavy_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 < p → ∀ y : ℝ, ∀ n : ℕ,
      ‖heavy p y n‖ ≤ C*p*Real.exp y*damp n := by
  obtain ⟨C,hc,h⟩ := density_exp 1
  refine ⟨C,hc,fun p hp y n => ?_⟩
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  rw [heavy,norm_mul,mass_norm]
  apply (mul_le_mul_of_nonneg_left (h _) (mass_nonneg n)).trans_eq
  rw [one_mul,Real.exp_add,Real.exp_sub,Real.exp_log hp,
    Real.exp_log (by positivity : 0<(n:ℝ)),damp]
  ring

def pairCost (v : ℕ × ℕ) := damp v.1 * damp v.2

theorem pairCost_sum : Summable pairCost := by
  unfold pairCost
  simpa only [Real.norm_of_nonneg (damp_nonneg _),norm_mul] using
    damp_summable.norm.mul_norm damp_summable.norm

theorem oneTerm_bound (κ : ℕ) (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, ∀ v,
      ‖oneTerm κ p x y v‖ ≤ C*Real.exp (x+y)*pairCost v := by
  obtain ⟨C,hc,h⟩ := heavy_bound
  have hk := majorD_nonneg κ
  refine ⟨C*majorD κ*p^2,by positivity,fun x y v => ?_⟩
  rw [oneTerm,norm_mul]
  apply (mul_le_mul (h p hp y v.1) (row_bound κ (by positivity : 0<p*Real.exp x) v.2)
    (norm_nonneg _) (by have := damp_nonneg v.1;positivity)).trans_eq
  rw [Real.exp_add,pairCost]
  ring

end
end YoungWu.Band.Split
end

-- RSPrimitive
section
open Complex MeasureTheory Filter Set
open scoped Topology
namespace YoungWu.Band.Split

noncomputable section

def J (x : ℝ) := reciprocityPositiveMellin (Real.exp x)
def jTerm (x t : ℝ) := reciprocityPositiveKernel t * exp (line t * ((-x:ℝ):ℂ))
def dTerm (x t : ℝ) := (-2:ℂ) * (gauss (line t) * exp (line t * ((-x:ℝ):ℂ)))

theorem J_eq (x : ℝ) : J x = c * ∫ t : ℝ, jTerm x t := by
  rw [J,reciprocityPositiveMellin]
  apply congrArg (fun v : ℂ => c * v)
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only [jTerm]
  rw [pos_cpow (Real.exp_pos x),Real.log_exp,ofReal_neg,neg_mul,mul_neg]

theorem J_symm (x : ℝ) : J x + J (-x) = 2 := by
  unfold J
  rw [Real.exp_neg]
  exact reciprocity_positive_mellin_inv (Real.exp_pos _)

theorem jTerm_norm (x t : ℝ) :
    ‖jTerm x t‖ = ‖reciprocityPositiveKernel t‖ * Real.exp (-x) := by
  simp [jTerm,Complex.norm_exp]

theorem dTerm_norm (x t : ℝ) :
    ‖dTerm x t‖ = 2 * ‖gauss (line t)‖ * Real.exp (-x) := by
  simp [dTerm,Complex.norm_exp,mul_assoc]

theorem jTerm_integrable (x : ℝ) : Integrable (jTerm x) := by
  have hc : Continuous (fun t => exp (line t * ((-x:ℝ):ℂ))) := by unfold line;fun_prop
  exact YoungWu.ReciprocityPositive.positive_integrable.mul_bdd hc.aestronglyMeasurable
    (c:=Real.exp (-x)) (.of_forall fun t => by simp [Complex.norm_exp])

theorem dTerm_cont (x : ℝ) : Continuous (dTerm x) := by
  unfold dTerm gauss line pol
  fun_prop

theorem J_raw :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖J x‖ ≤ C * Real.exp (-x) := by
  refine ⟨‖c‖ * ∫ t, ‖reciprocityPositiveKernel t‖,
    mul_nonneg (norm_nonneg _) (integral_nonneg fun t => norm_nonneg _),fun x => ?_⟩
  rw [J_eq,norm_mul]
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)).trans_eq
  simp only [jTerm_norm,integral_mul_const,mul_assoc]

theorem J_tendsto : Tendsto J atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := J_raw
  apply squeeze_zero_norm h
  simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C

theorem jTerm_dx (x t : ℝ) :
    HasDerivAt (fun y => jTerm y t) (dTerm x t) x := by
  have hv : HasDerivAt (fun y : ℝ => ((-y:ℝ):ℂ)) (-1) x := by
    simpa using (hasDerivAt_id' x).neg.ofReal_comp
  have h := ((hv.const_mul (line t)).cexp).const_mul (reciprocityPositiveKernel t)
  have he : dTerm x t = reciprocityPositiveKernel t *
      (exp (line t * ((-x:ℝ):ℂ)) * (line t * -1)) := by
    rw [dTerm,gauss,pol,reciprocityPositiveKernel,
      show (2:ℂ)*line t^2=line t^2+line t^2 by ring,exp_add]
    have ht := line_ne_zero t
    field_simp
  rw [he]
  exact h

theorem J_dx (x : ℝ) : HasDerivAt J (-2 * density (-x)) x := by
  have hx : Ioo (x-1) (x+1) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hm := (gauss_line_integrable.norm.const_mul (2:ℝ)).mul_const (Real.exp (1-x))
  have hd : ∀ᵐ t : ℝ, ∀ y ∈ Ioo (x-1) (x+1),
      ‖dTerm y t‖ ≤ 2 * ‖gauss (line t)‖ * Real.exp (1-x) := by
    filter_upwards with t y hy
    rw [dTerm_norm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hy.1])) (by positivity)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=jTerm) (F':=dTerm) hx
    (.of_forall fun y => (jTerm_integrable y).aestronglyMeasurable) (jTerm_integrable x)
    (dTerm_cont x).aestronglyMeasurable hd hm
    (.of_forall fun t y _ => jTerm_dx y t)).2.const_mul c
  rw [show J = fun y => c * ∫ t : ℝ, jTerm y t from funext J_eq]
  apply h.congr_deriv
  rw [density]
  simp only [dTerm,integral_const_mul]
  ring

end
end YoungWu.Band.Split
end

-- RSJet
section
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace YoungWu.Band.Split
noncomputable section

theorem derivative_J : deriv J = fun x => -2 * density (-x) :=
  funext fun x => (J_dx x).deriv

theorem J_smooth : ContDiff ℝ ∞ J := by
  rw [contDiff_infty_iff_deriv,derivative_J]
  exact ⟨fun x => (J_dx x).differentiableAt,
    contDiff_const.mul (density_smooth.comp contDiff_id.neg)⟩

theorem J_jet (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv (n+1) J x‖ = 2 * ‖iteratedDeriv n density (-x)‖ := by
  rw [iteratedDeriv_succ',derivative_J,iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_neg]
  simp [norm_mul,norm_smul]

theorem J_bound {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖J x‖ ≤ C * Real.exp (-A*x) := by
  obtain ⟨C,hc,g⟩ := density_exp A
  refine ⟨2*C/A,by positivity,fun x => ?_⟩
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) x).const_mul (2*C)
  have hm : ∀ s : ℝ, ‖(-2:ℂ)*density (-s)‖ ≤ 2*C * Real.exp (-A*s) := by
    intro s
    rw [norm_mul,norm_neg,Complex.norm_ofNat,mul_assoc,neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left (g _) (by norm_num)
  have ct : Continuous (fun s => (-2:ℂ)*density (-s)) :=
    continuous_const.mul (density_smooth.continuous.comp continuous_neg)
  have hint : IntegrableOn (fun s => (-2:ℂ)*density (-s)) (Ioi x) :=
    hi.mono' ct.aestronglyMeasurable (.of_forall hm)
  have e := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => J_dx t) hint J_tendsto
  rw [zero_sub] at e
  calc
    ‖J x‖ = ‖∫ s in Ioi x, (-2:ℂ)*density (-s)‖ := by rw [e,norm_neg]
    _ ≤ ∫ s in Ioi x, 2*C * Real.exp (-A*s) :=
      (norm_integral_le_integral_norm _).trans (integral_mono hint.norm hi hm)
    _ = _ := by
      rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
      ring

private theorem finite_sup (L : ℕ → ℝ → ℝ) (a : ℝ)
    (h : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, L j x ≤ C * Real.exp (a*x)) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≤ D, ∀ x : ℝ, L n x ≤ C * Real.exp (a*x) := by
  induction D with
  | zero =>
    obtain ⟨C,hc,g⟩ := h 0
    refine ⟨C+1,by positivity,fun n hn x => ?_⟩
    rw [Nat.eq_zero_of_le_zero hn]
    exact (g x).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  | succ j ih =>
    obtain ⟨C,hc,g⟩ := ih
    obtain ⟨B,hb,f⟩ := h (j+1)
    refine ⟨C+B,by positivity,fun n hn x => ?_⟩
    rcases Nat.eq_or_lt_of_le hn with rfl|hl
    · exact (f x).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    · exact (g n (by omega) x).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

theorem J_left (D : ℕ) {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≤ D, ∀ x : ℝ,
      ‖iteratedDeriv n J x - (if n = 0 then 2 else 0)‖ ≤ C * Real.exp (A*x) := by
  apply finite_sup (fun n x => ‖iteratedDeriv n J x - (if n = 0 then 2 else 0)‖) A _ D
  intro n
  cases n with
  | zero =>
    obtain ⟨C,hc,g⟩ := J_bound ha
    refine ⟨C,hc,fun x => ?_⟩
    rw [iteratedDeriv_zero,if_pos rfl,show J x - 2 = -J (-x) by
      have h := J_symm x
      linear_combination h,norm_neg,← neg_mul_neg A x]
    exact g _
  | succ j =>
    obtain ⟨C,hc,g⟩ := density_bound j (-A)
    refine ⟨2*C,by positivity,fun x => ?_⟩
    rw [if_neg (Nat.succ_ne_zero j),sub_zero,J_jet,mul_assoc,← neg_mul_neg A x]
    exact mul_le_mul_of_nonneg_left (g _) (by norm_num)

end
end YoungWu.Band.Split
end

-- RSRelease
section
open MeasureTheory Set
namespace YoungWu.Band.Split
noncomputable section

theorem density_weight (a : ℝ) :
    Integrable (fun t : ℝ => ‖density t‖ * Real.exp (a * |t|)) := by
  obtain ⟨C,_,h⟩ := density_exp (1+a)
  obtain ⟨D,_,g⟩ := density_exp (-(1+a))
  have c : Continuous (fun t : ℝ => ‖density t‖ * Real.exp (a * |t|)) :=
    density_smooth.continuous.norm.mul (by fun_prop)
  rw [← integrableOn_univ,← (Iic_union_Ioi : Iic (0:ℝ) ∪ Ioi 0 = univ)]
  apply IntegrableOn.union
  · refine ((integrableOn_exp_mul_Iic zero_lt_one 0).const_mul C).mono'
      c.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (s:=Iic (0:ℝ)) measurableSet_Iic] with t ht
    rw [Real.norm_of_nonneg (by positivity),abs_of_nonpos (mem_Iic.mp ht)]
    apply (mul_le_mul_of_nonneg_right (h t) (Real.exp_pos _).le).trans_eq
    rw [mul_assoc,← Real.exp_add]
    ring_nf
  · refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) 0).const_mul D).mono'
      c.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (by positivity),abs_of_pos (mem_Ioi.mp ht)]
    apply (mul_le_mul_of_nonneg_right (g t) (Real.exp_pos _).le).trans_eq
    rw [mul_assoc,← Real.exp_add]
    ring_nf

theorem density_integrable : Integrable density := by
  apply (integrable_norm_iff density_smooth.continuous.aestronglyMeasurable).mp
  simpa using density_weight 0

theorem J_interval (a b : ℝ) :
    (if a ≤ b then J a - J b else 0) = 2 * ∫ s in Icc a b, density (-s) := by
  split_ifs with hab
  · have hc : Continuous (fun s => (-2:ℂ)*density (-s)) :=
      continuous_const.mul (density_smooth.continuous.comp continuous_neg)
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
      (fun t _ => J_dx t) (hc.intervalIntegrable a b)
    rw [intervalIntegral.integral_of_le hab,integral_const_mul] at e
    rw [integral_Icc_eq_integral_Ioc]
    linear_combination e
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hab)]

def shiftT (T u t : ℝ) := 2 * (Real.log u - Real.log T) + t
def shiftR (r u t : ℝ) := 2 * (Real.log u - Real.log r) - t
def released (r T u t : ℝ) : ℂ :=
  if t ≤ Real.log T - Real.log r then J (shiftT T u t) - J (shiftR r u t) else 0

theorem cutoff_iff {r T u : ℝ} (hr : 0 < r) (ht : 0 < T) (hu : 0 < u)
    (s t : ℝ) :
    s ∈ Icc (shiftT T u t) (shiftR r u t) ↔
      r ≤ u * Real.exp (-(s+t)/2) ∧ u ≤ T * Real.exp ((s-t)/2) := by
  rw [mem_Icc,shiftT,shiftR,← Real.log_le_log_iff hr (by positivity : 0 < u * Real.exp (-(s+t)/2)),
    ← Real.log_le_log_iff hu (by positivity : 0 < T * Real.exp ((s-t)/2)),
    Real.log_mul hu.ne' (Real.exp_pos _).ne',Real.log_mul ht.ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem release {r T u : ℝ} (hr : 0 < r) (ht : 0 < T) (hu : 0 < u)
    (t : ℝ) :
    released r T u t =
      2 * ∫ s : ℝ, if r ≤ u * Real.exp (-(s+t)/2) ∧ u ≤ T * Real.exp ((s-t)/2)
        then density (-s) else 0 := by
  have h : t ≤ Real.log T - Real.log r ↔ shiftT T u t ≤ shiftR r u t := by
    unfold shiftT shiftR
    constructor <;> intro <;> linarith
  rw [released,if_congr h rfl rfl,J_interval,← integral_indicator measurableSet_Icc]
  simp only [indicator,cutoff_iff hr ht hu]

end
end YoungWu.Band.Split
end

-- RAFree
section
open Real Finset YoungWu.Divided YoungWu.Band.Split

namespace YoungWu.Angle.RA

abbrev Cell := ℕ × ℕ × ℕ × ℕ

noncomputable def raw (p : ℕ) (T t : ℝ) (i : Cell) : ℂ :=
  let (h,r,l,d) := i
  let u := ray (p*r) l d / (4*π)
  (charge p h r l : ℂ) * (kl d (p*r) l * ((2*π/(d:ℝ):ℝ):ℂ)) *
    W (2*log h + log l - 2*log u) * released r T u t

theorem kl_est {d : ℕ} [NeZero d] (a b : ℕ) :
    kl d a b = estKloosterman (a : ZMod d) (b : ZMod d) := by
  simp only [kl, dite_eq_right (NeZero.ne d), Erdos287.MaassPoincare.kloostermanSum,
    estKloosterman, Int.cast_natCast]

theorem kl_plain {d : ℕ} (dp : 0 < d) (a b : ℕ) :
    ‖kl d a b‖ ≤ d := by
  letI : NeZero d := ⟨dp.ne'⟩
  rw [kl_est, estKloosterman]
  apply (norm_sum_le ..).trans
  have un (t : ZMod d) : ‖ZMod.stdAddChar t‖ = 1 := Circle.norm_coe _
  simp only [un, sum_const, card_univ, nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient]
  exact_mod_cast Nat.totient_le d

theorem raw_zero (p : ℕ) (T t : ℝ) {h r l d : ℕ} (hz : h = 0 ∨ r = 0 ∨ l = 0 ∨ d = 0) :
    raw p T t (h,r,l,d) = 0 := by
  rcases hz with rfl|rfl|rfl|rfl <;> simp [raw, charge]

end YoungWu.Angle.RA
end

-- RSDual
section
open Real Finset
namespace YoungWu.Band.Split
open YoungWu.Divided YoungWu.Angle

noncomputable section

def priceRow (a d : ℕ) (X : ℝ) (l : ℕ) :=
  (mass l:ℂ) * kl d a l * reciprocityPositiveMellin ((l:ℝ)/((d:ℝ)^2/X))

theorem price_sum (a d : ℕ) (hd : 0<d) {X : ℝ} (hx : 0<X) :
    HasSum (priceRow a d X) (reciprocityPositiveClass d a X) := by
  letI : NeZero d := ⟨hd.ne'⟩
  let v (l : ℕ) := (l.divisors.card:ℂ)*estKloosterman ((a:ℤ):ZMod d) (l:ZMod d)
  let H := fun t => estDualSum ((a:ℤ):ZMod d) 1 (argLine t)
  have h := YoungWu.ReciprocityPositive.line_series reciprocityPositiveKernel H v
    (by positivity : 0 < (d:ℝ)^2/X) YoungWu.ReciprocityPositive.positive_integrable
    (fun t => reciprocity_fourth_series a (by rw [re_argLine];norm_num) d)
  let f := fun l : ℕ => v l*(l:ℂ)^(-(1/2:ℂ)) *
    reciprocityPositiveMellin ((l:ℝ)/((d:ℝ)^2/X))
  have hs : Summable f := h.2.summable
  rw [reciprocityPositiveClass,dite_eq_right hd.ne']
  apply hs.hasSum.congr_fun
  intro l
  rw [priceRow,RA.kl_est,← mass_eq]
  simp only [f,v,Int.cast_natCast]
  ring

def u (a l d : ℕ) : ℝ := ray a l d / (4*π)
def xFirst (p : ℕ) (y : ℝ) := p*exp (-y)
def xLast (p : ℕ) (T y : ℝ) := p*exp (y-2*log T)

variable {p r h d l a : ℕ} {T : ℝ}

theorem u_eq (a l d : ℕ) : u a l d = √((a:ℝ)*l)/d := by
  rw [u,ray,div_right_comm]
  rw [mul_div_cancel_left₀ _ (by positivity : (4:ℝ)*π ≠ 0)]

theorem log_u (ap : 0<a) (lp : 0<l) (dp : 0<d) :
    2*log (u a l d) = log a + log l - 2*log d := by
  rw [u_eq,log_div (by positivity) (by positivity),log_sqrt (by positivity),
    log_mul (by positivity) (by positivity)]
  ring

theorem log_right (pp : 0<p) (rp : 0<r) (lp : 0<l) (dp : 0<d) (T t : ℝ) :
    reciprocityPositiveMellin ((l:ℝ) / ((d:ℝ)^2/xLast p T (t+log r))) =
      J (shiftT T (u (p*r) l d) t) := by
  have e : log ((l:ℝ) / ((d:ℝ)^2/xLast p T (t+log r))) =
      shiftT T (u (p*r) l d) t := by
    rw [xLast,log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
      log_pow,log_mul (by positivity) (by positivity),log_exp,shiftT,mul_sub,
      log_u (Nat.mul_pos pp rp) lp dp,Nat.cast_mul,log_mul (by positivity) (by positivity)]
    push_cast
    ring
  rw [J,← e,exp_log (by unfold xLast;positivity)]

theorem log_left (pp : 0<p) (rp : 0<r) (lp : 0<l) (dp : 0<d) (t : ℝ) :
    reciprocityPositiveMellin ((l:ℝ) / ((d:ℝ)^2/xFirst p (t+log r))) =
      J (shiftR r (u (p*r) l d) t) := by
  have e : log ((l:ℝ) / ((d:ℝ)^2/xFirst p (t+log r))) =
      shiftR r (u (p*r) l d) t := by
    rw [xFirst,log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
      log_pow,log_mul (by positivity) (by positivity),log_exp,shiftR,mul_sub,
      log_u (Nat.mul_pos pp rp) lp dp,Nat.cast_mul,log_mul (by positivity) (by positivity)]
    push_cast
    ring
  rw [J,← e,exp_log (by unfold xFirst;positivity)]

theorem u_window (ap : 0<a) (hp : 0<h) (lp : 0<l) (dp : 0<d) :
    2*log h + log l - 2*log (u a l d) = 2*log ((h*d:ℕ):ℝ) - log a := by
  rw [log_u ap lp dp,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  ring

theorem charge_eq (p r h l d : ℕ) :
    RA.charge p h r l * (2*π/(d:ℝ)) =
      2*π * (1/√((p*r:ℕ):ℝ)) * ((h*d:ℕ):ℝ)⁻¹ * mass l := by
  rw [RA.charge,Real.sqrt_mul (by positivity),mass,Nat.cast_mul,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end
end YoungWu.Band.Split
end

-- RSFactor
section
open Real Finset
namespace YoungWu.Band.Split
open YoungWu.Angle YoungWu.Divided
noncomputable section

theorem arrange {a : ℕ} (G : ℕ × ℕ → ℂ)
    (h : ∀ h d, h*d ∉ cut a → G (h,d) = 0) :
    (∑' v, G v) = ∑ D ∈ cut a, ∑ d ∈ D.divisors, G (D/d,d) := by
  let s := (cut a).biUnion Nat.divisorsAntidiagonal
  have hz : ∀ v ∉ s, G v = 0 := by
    rintro ⟨b,d⟩ hv
    apply h
    intro q
    exact hv (mem_biUnion.mpr ⟨b*d,q,Nat.mem_divisorsAntidiagonal.mpr
      ⟨rfl,Nat.ne_of_gt (mem_Icc.mp q).1⟩⟩)
  rw [tsum_eq_sum hz]
  unfold s
  rw [sum_biUnion]
  · exact sum_congr rfl fun D _ => Nat.sum_divisorsAntidiagonal' (n:=D) (fun h d => G (h,d))
  · intro i _ j _ ne
    exact disjoint_left.mpr fun v hv hw =>
      ne ((Nat.mem_divisorsAntidiagonal.mp hv).1.symm.trans
        (Nat.mem_divisorsAntidiagonal.mp hw).1)

theorem shaped_translate {p r : ℕ} (pp : 0<p) (rp : 0<r) (t : ℝ) (D : ℕ) :
    shaped (p*exp (t+log r)) (p*r) D =
      ((1/√((p*r:ℕ):ℝ):ℝ):ℂ) * density t *
        RA.W (2*log D-log ((p*r:ℕ):ℝ)) := by
  have c : exp (-(1/2)*log ((p*r:ℕ):ℝ)) = 1/√((p*r:ℕ):ℝ) := by
    rw [sqrt_ep (Nat.mul_pos pp rp),ep,neg_mul,exp_neg,one_div,one_div]
  have e : log (p*exp (t+log r)) - log ((p*r:ℕ):ℝ) = t := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_exp]
    ring
  rw [shaped,shape,c,e]

def differencePrice (p r : ℕ) (T t : ℝ) (D d l : ℕ) : ℂ :=
  (π:ℂ)*2 * shaped (p*exp (t+log r)) (p*r) D *
    ((D:ℂ)⁻¹ * (priceRow (p*r) d (xLast p T (t+log r)) l -
      priceRow (p*r) d (xFirst p (t+log r)) l))

set_option maxHeartbeats 600000 in
theorem differencePrice_eq {p r h d : ℕ} (pp : 0<p) (rp : 0<r) (hp : 0<h) (dp : 0<d)
    {T t : ℝ} (le : t ≤ log T - log r) (l : ℕ) :
    differencePrice p r T t (h*d) d l =
      density t * RA.raw p T t (h,r,l,d) := by
  rcases eq_zero_or_pos l with rfl|lp
  · rw [RA.raw_zero p T t (Or.inr (Or.inr (Or.inl rfl)))]
    simp [differencePrice,priceRow]
  rw [differencePrice,shaped_translate pp rp,priceRow,priceRow,
    log_right pp rp lp dp,log_left pp rp lp dp]
  simp only [RA.raw,released,ite_eq_left le]
  change _ = density t * ((RA.charge p h r l:ℂ) *
    (kl d (p*r) l * ((2*π/(d:ℝ):ℝ):ℂ)) *
    RA.W (2*log h + log l - 2*log (u (p*r) l d)) *
    (J (shiftT T (u (p*r) l d) t) - J (shiftR r (u (p*r) l d) t)))
  rw [u_window (Nat.mul_pos pp rp) hp lp dp]
  have eq := congrArg (fun x : ℝ => (x:ℂ)) (charge_eq p r h l d)
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_ofNat] at eq
  rw [mul_left_comm (RA.charge p h r l:ℂ),eq]
  ring

theorem differencePrice_sum {p r : ℕ} (pp : 0<p) (rp : 0<r)
    (T t : ℝ) (D d : ℕ) (dp : 0<d) :
    HasSum (differencePrice p r T t D d)
      ((π:ℂ)*2 * shaped (p*exp (t+log r)) (p*r) D *
        ((D:ℂ)⁻¹ * (reciprocityPositiveClass d (p*r:ℕ) (xLast p T (t+log r)) -
          reciprocityPositiveClass d (p*r:ℕ) (xFirst p (t+log r))))) := by
  have hx : 0<xLast p T (t+log r) := by unfold xLast;positivity
  have hy : 0<xFirst p (t+log r) := by unfold xFirst;positivity
  exact (((price_sum (p*r) d dp hx).sub (price_sum (p*r) d dp hy)).mul_left _).mul_left _

end
end YoungWu.Band.Split
end
