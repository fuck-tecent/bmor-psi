import Conjectures.Goldbach.MontgomeryVaughan1974HilbertInequalityDirichletPolynomials
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory Finset
open scoped Real
noncomputable section
private def Ei (x : ℝ) := Complex.exp (Complex.I * (x:ℂ))
private lemma neI (x) : ‖Ei x‖ = 1 := by simp [Ei,Complex.norm_exp]
private lemma addI (x y) : Ei (x+y) = Ei x*Ei y := by simp [Ei,mul_add,Complex.exp_add]
private lemma argI (z : ℂ) : (‖z‖:ℂ)*Ei z.arg = z := by
  rw [Ei,mul_comm Complex.I,Complex.norm_mul_exp_arg_mul_I]
private lemma unitI (x) : Ei x * star (Ei x) = 1 := by
  rw [Complex.star_def,Complex.mul_conj,← Complex.sq_norm,neI];simp
private lemma chordI (x y : ℝ) : ‖Ei x-Ei y‖ ≤ |x-y| := by
  have h : Ei x-Ei y = (Ei (x-y)-1)*Ei y := by rw [sub_mul,← addI,sub_add_cancel,one_mul]
  rw [h,norm_mul,neI,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le
private lemma reverseI (x : ℝ) (h : |x| ≤ π) : |x| ≤ 2*‖Ei x-1‖ := by
  have e : |x/2| ≤ π/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith
  have u := Real.mul_abs_le_abs_sin e
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at u
  have p := Real.pi_pos
  field_simp at u
  rw [Ei,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [Real.pi_lt_four,abs_nonneg (Real.sin (x/2))]
private lemma liftI (Z : ℕ → ℂ) : ∃ b : ℕ → ℝ,
    (∀ j,Ei (b j) = Ei (Z j).arg) ∧
    (∀ j,|b (j+1)-b j| ≤ 2*‖Ei (b (j+1))-Ei (b j)‖) := by
  let z (j : ℕ) := Ei (Z j).arg
  let a (j : ℕ) := (z (j+1)*star (z j)).arg
  let b : ℕ → ℝ := fun n => Nat.rec (motive:=fun _ => ℝ) (Z 0).arg (fun j x => a j+x) n
  have step (j) : b (j+1) = a j + b j := rfl
  have e (j) : Ei (b j) = z j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have u := argI (z (j+1)*star (z j))
      have nz (i) : ‖z i‖ = 1 := neI _
      rw [norm_mul,norm_star,nz,nz,mul_one,Complex.ofReal_one,one_mul] at u
      rw [step,addI,ih,show Ei (a j) = _ from u,mul_assoc,mul_comm (star (z j)),
        show z j*star (z j) = 1 from unitI _,mul_one]
  refine ⟨b,e,?_⟩
  intro j
  rw [step,add_sub_cancel_right,addI,← sub_one_mul,norm_mul,neI,mul_one]
  exact reverseI _ (Complex.abs_arg_le_pi _)

private lemma residualI (z : ℂ) (t : ℝ) :
    ‖z-Ei t*star z‖^2 = 2*‖z‖^2 - 2*(star (Ei t)*z^2).re := by
  have h (a b : ℂ) : ‖a-b‖^2 = ‖a‖^2+‖b‖^2-2*(star b*a).re := by
    have sq (w : ℂ) : ‖w‖^2 = w.im^2+w.re^2 := by linarith [Complex.sq_norm_sub_sq_re w]
    rw [sq,sq,sq,Complex.sub_im,Complex.sub_re,Complex.star_def,Complex.mul_re,
      Complex.conj_re,Complex.conj_im]
    ring
  rw [h,norm_mul,neI,norm_star,one_mul,star_mul,star_star,mul_comm z (star (Ei t)),mul_assoc,
    ← sq,two_mul (‖z‖^2)]

private lemma triI (z w : ℂ) : ‖z-w‖^2 ≤ 2*‖z‖^2+2*‖w‖^2 := by
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z w) 2,sq_nonneg (‖z‖-‖w‖)]

open Filter
private def iiMV : Prop := (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ T : ℝ, 0 < T →
    ∀ N : ℕ, 1 ≤ N →
      ∀ a : ℕ → ℂ,
        |MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) T))
            (fun t : ℝ =>
              ‖Finset.sum (Finset.Icc 1 N)
                (fun n : ℕ => a n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I)))‖ ^ 2) -
          T * Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ‖a n‖ ^ 2)| ≤
          C * Finset.sum (Finset.Icc 1 N) (fun n : ℕ => (n : ℝ) * ‖a n‖ ^ 2))

private def iiSum (K : ℕ) (a : ℕ → ℂ) (u : ℝ) :=
  ∑ n ∈ Icc 1 K, a n * Ei (-Real.log n*u)
private def iiEn (K : ℕ) (a : ℕ → ℂ) := ∑ n ∈ Icc 1 K, ‖a n‖^2
private lemma iiCont (K : ℕ) (a : ℕ → ℂ) : Continuous (iiSum K a) := by
  unfold iiSum Ei;fun_prop
private lemma iiEN (K : ℕ) (a : ℕ → ℂ) : 0 ≤ iiEn K a := by unfold iiEn;positivity
private lemma iiCp {n : ℕ} (h : 1 ≤ n) (u : ℝ) :
    (n:ℂ)^(-(u:ℂ)*Complex.I) = Ei (-Real.log n*u) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h
  rw [← Complex.ofReal_natCast,Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),
    ← Complex.ofReal_log hn.le,Ei,Complex.ofReal_mul,Complex.ofReal_neg]
  congr 1;ring


private def iiMean (C : ℝ) := ∀ (K : ℕ) (a : ℕ → ℂ) (s t : ℝ), 1 ≤ K → s < t →
    t-s ≤ 100*(K:ℝ) → (∫ u in s..t, ‖iiSum K a u‖^2) ≤ C*(K:ℝ)*iiEn K a
private lemma iiMeanEx (mv : iiMV) : ∃ C : ℝ, 1 ≤ C ∧ iiMean C := by
  obtain ⟨c,hc,H⟩ := mv
  refine ⟨100+c,by linarith,?_⟩
  intro K a s t hk ht hlen
  let b (n : ℕ) := a n*Ei (-Real.log n*s)
  have hb (n) : ‖b n‖ = ‖a n‖ := by simp [b,neI]
  have h := (abs_le.mp (H (t-s) (by linarith) K hk b)).2
  have e (u : ℝ) : (∑ n ∈ Icc 1 K, b n*(n:ℂ)^(-(u:ℂ)*Complex.I)) = iiSum K a (s+u) := by
    refine sum_congr rfl fun n hn => ?_
    rw [iiCp (mem_Icc.mp hn).1]
    unfold b
    rw [mul_assoc,← addI,mul_add]
  simp_rw [e,hb] at h
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : 0 ≤ t-s),
    intervalIntegral.integral_comp_add_left (fun u => ‖iiSum K a u‖^2) s,add_zero,add_sub_cancel] at h
  have h2 : (∑ n ∈ Icc 1 K, (n:ℝ)*‖a n‖^2) ≤ (K:ℝ)*iiEn K a := by
    rw [iiEn,mul_sum]
    exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_right
      (by exact_mod_cast (mem_Icc.mp hn).2) (sq_nonneg _)
  change _ - (t-s)*iiEn K a ≤ _ at h
  linarith only [h,mul_le_mul_of_nonneg_left h2 hc.le,mul_le_mul_of_nonneg_right hlen (iiEN K a)]

private def iiW (K : ℕ) (a : ℕ → ℂ) (w u : ℝ) := Ei (w*u)*iiSum K a u
private def iiLow (a : ℕ → ℂ) (w L : ℝ) (n : ℕ) :=
  if |w-Real.log n| < 1/L then a n else 0
private def iiPrim (a : ℕ → ℂ) (w L : ℝ) (n : ℕ) :=
  if |w-Real.log n| < 1/L then 0 else a n/(Complex.I*((w-Real.log n:ℝ):ℂ))
private lemma iiWc (K : ℕ) (a : ℕ → ℂ) (w : ℝ) : Continuous (iiW K a w) :=
  (show Continuous (fun u => Ei (w*u)) by unfold Ei;fun_prop).mul (iiCont _ _)
private lemma iiWn (K : ℕ) (a : ℕ → ℂ) (w u : ℝ) : ‖iiW K a w u‖ = ‖iiSum K a u‖ := by
  rw [iiW,norm_mul,neI,one_mul]
private lemma iiWe (K : ℕ) (a : ℕ → ℂ) (w u : ℝ) :
    iiW K a w u = ∑ n ∈ Icc 1 K,a n*Ei ((w-Real.log n)*u) := by
  rw [iiW,iiSum,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_left_comm,← addI,sub_mul,neg_mul,sub_eq_add_neg]
private lemma iiD {g : ℝ → ℝ} {v x : ℝ} (dg : HasDerivAt g v x) :
    HasDerivAt (fun u => Ei (g u)) (Ei (g x)*(Complex.I*(v:ℂ))) x :=
  (dg.ofReal_comp.const_mul Complex.I).cexp


private lemma iiPd (K : ℕ) (a : ℕ → ℂ) (w L u : ℝ) (hL : 0 < L) :
    HasDerivAt (iiW K (iiPrim a w L) w)
      (iiW K a w u-iiW K (iiLow a w L) w u) u := by
  have eq (c : ℕ → ℂ) : iiW K c w =
      fun y => ∑ n ∈ Icc 1 K,c n*Ei ((w-Real.log n)*y) := funext (iiWe K c w)
  rw [eq,iiWe,iiWe,← sum_sub_distrib]
  refine HasDerivAt.fun_sum fun n hn => ?_
  have hu := ((hasDerivAt_id' u).const_mul (w-Real.log n))
  rw [mul_one] at hu
  have d := (iiD hu).const_mul (iiPrim a w L n)
  convert d using 1
  unfold iiLow iiPrim
  split
  · ring
  next h =>
    have hz : w-Real.log n ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) (not_lt.mp h))
    have hc : ((w-Real.log n:ℝ):ℂ) ≠ 0 := by exact_mod_cast hz
    field_simp;ring


private def iiUnit (a : ℕ → ℂ) := ∀ n : ℕ, 1 ≤ n → ‖a n‖^2 = 1/(n:ℝ)
private lemma iiEn0 {a : ℕ → ℂ} (ha : iiUnit a) {K : ℕ} {L : ℝ}
    (hL : L = Real.log K) (hl : 1 ≤ L) : iiEn K a ≤ 2*L := by
  have h := harmonic_le_one_add_log K
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have he : iiEn K a = ∑ n ∈ Icc 1 K,(n:ℝ)⁻¹ := by
    refine sum_congr rfl fun n hn => ?_
    rw [ha n (mem_Icc.mp hn).1,one_div]
  rw [he];linarith
private lemma iiEP {K : ℕ} {a : ℕ → ℂ} {L : ℝ} (hL : 0 < L)
    (h : iiEn K a ≤ 2*L) (w : ℝ) : iiEn K (iiPrim a w L) ≤ 2*L^3 := by
  calc
    _ ≤ L^2*iiEn K a := by
      rw [iiEn,iiEn,mul_sum]
      refine sum_le_sum fun n hn => ?_
      rw [← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      unfold iiPrim;split
      · rw [norm_zero];positivity
      next hh =>
        have h1 := not_lt.mp hh
        rw [norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
        rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h1)]
        nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hL).mp h1) (norm_nonneg (a n))]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg L)]


private lemma iiEnd {K : ℕ} {a : ℕ → ℂ} {L : ℝ}
    (h : iiEn K a ≤ 2*L^3) (hK : 2000000000000*L^3 ≤ (K:ℝ)) (w u : ℝ) :
    ‖iiW K a w u‖ ≤ (K:ℝ)/1000000 := by
  rw [iiWn,iiSum]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul,neI,mul_one]
  have hc := sum_mul_sq_le_sq_mul_sq (Icc 1 K) (fun _ => (1:ℝ)) (fun n => ‖a n‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,
    Nat.add_sub_cancel] at hc
  change _ ≤ (K:ℝ)*iiEn K a at hc
  have he : iiEn K a ≤ (K:ℝ)/1000000000000 := by linarith
  nlinarith only [hc,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg K),
    Nat.cast_nonneg (α:=ℝ) K]
private lemma iiLg {x y k : ℝ} (h : 0 < x) (h' : x ≤ y) (hk : y ≤ k) :
    y-x ≤ k*(Real.log y-Real.log x) := by
  have hy := h.trans_le h'
  have hl := Real.one_sub_inv_le_log_of_pos (div_pos hy h)
  rw [Real.log_div hy.ne' h.ne',inv_div] at hl
  have u := mul_le_mul_of_nonneg_left hl hy.le
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hy.ne'] at u
  exact u.trans (mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr (Real.log_le_log h h')))
private lemma iiBand {K : ℕ} {w L : ℝ} (hl : 10 ≤ L) (hK : L ≤ K)
    (hx : (K:ℝ)/4 ≤ Real.exp w) (hy : Real.exp w ≤ (K:ℝ)/2)
    {n : ℕ} (hn : n ∈ Icc 1 K) (h : |w-Real.log n| < 1/L) :
    |(n:ℝ)-Real.exp w| ≤ (K:ℝ)/L ∧ (K:ℝ)/8 ≤ (n:ℝ) := by
  have h0 : 0 < L := by linarith
  have hk : 0 ≤ (K:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hnK : (n:ℝ) ≤ K := by exact_mod_cast (mem_Icc.mp hn).2
  have hb : |(n:ℝ)-Real.exp w| ≤ (K:ℝ)/L := by
    rcases le_total (n:ℝ) (Real.exp w) with h1|h1
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h1)]
      have hi := iiLg hn' h1 (by linarith : Real.exp w ≤ K)
      rw [Real.log_exp] at hi
      exact hi.trans ((mul_le_mul_of_nonneg_left (abs_lt.mp h).2.le hk).trans_eq (by ring))
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    have hi := iiLg (Real.exp_pos w) h1 hnK
    rw [Real.log_exp] at hi
    exact hi.trans ((mul_le_mul_of_nonneg_left
      (by linarith [(abs_lt.mp h).1] : Real.log n-w ≤ 1/L) hk).trans_eq (by ring))
  have ht : (K:ℝ)/L ≤ (K:ℝ)/8 := by rw [div_le_iff₀ h0];nlinarith
  exact ⟨hb,by linarith [(abs_le.mp hb).1]⟩


private lemma iiELow {K : ℕ} {a : ℕ → ℂ} (ha : iiUnit a) {w L : ℝ}
    (hl : 10 ≤ L) (hK : L ≤ K) (hx : (K:ℝ)/4 ≤ Real.exp w) (hy : Real.exp w ≤ (K:ℝ)/2) :
    iiEn K (iiLow a w L) ≤ 24/L := by
  let S := (Icc 1 K).filter fun n : ℕ => |w-Real.log n| < 1/L
  have hp : 0 < L := by linarith
  have hk : 0 < (K:ℝ) := by linarith
  have hb (n : ℕ) (hn : n ∈ S) := iiBand hl hK hx hy (mem_filter.mp hn).1 (mem_filter.mp hn).2
  have hc : (S.card:ℝ) ≤ 3*(K:ℝ)/L := by
    by_cases hs : S.Nonempty
    · let i := S.min' hs
      let j := S.max' hs
      have hi : i ∈ S := S.min'_mem hs
      have hj : j ∈ S := S.max'_mem hs
      have hsub : S ⊆ Icc i j := fun n hn => mem_Icc.mpr ⟨S.min'_le _ hn,S.le_max' _ hn⟩
      have ht := card_le_card hsub
      rw [Nat.card_Icc] at ht
      have hij : i ≤ j := S.min'_le _ hj
      have h' : (S.card:ℝ)+i ≤ (j:ℝ)+1 := by exact_mod_cast (show S.card+i ≤ j+1 by omega)
      have h1 : 1 ≤ (K:ℝ)/L := (one_le_div hp).mpr hK
      rw [mul_div_assoc]
      linarith [(abs_le.mp (hb i hi).1).1,(abs_le.mp (hb j hj).1).2]
    rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero];positivity
  calc
    _ = ∑ n ∈ S,‖a n‖^2 := by
      unfold S iiEn iiLow
      rw [sum_filter]
      refine sum_congr rfl fun n _ => ?_
      split <;> simp
    _ ≤ ∑ _n ∈ S,8/(K:ℝ) := by
      refine sum_le_sum fun n hn => ?_
      have h1 := (mem_Icc.mp (mem_filter.mp hn).1).1
      rw [ha n h1,div_le_div_iff₀ (by exact_mod_cast h1) hk]
      linarith [(hb n hn).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 8/(K:ℝ))).trans_eq (by field_simp;ring)

private lemma iiOne {K : ℕ} {a : ℕ → ℂ} (hk : 1 ≤ K) {L : ℝ} (hl : 10 ≤ L)
    (u : ℝ) : iiW K (iiLow a 0 L) 0 u = a 1 := by
  rw [iiWe,sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hk⟩)]
  · have hl' : 0 < L := by linarith
    simp [iiLow,Ei,hl']
  intro n hn hne
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := mem_Icc.mp hn;omega)
  have h3 := Real.log_le_log (by norm_num : (0:ℝ) < 2) h2
  have h4 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h4
  have h5 : 1/L ≤ 1/2 := by rw [div_le_iff₀ (by linarith : 0 < L)];linarith
  have hh : ¬|0-Real.log n| < 1/L := by linarith [neg_le_abs (0-Real.log n)]
  rw [iiLow,if_neg hh,zero_mul]
private lemma iiMain {K : ℕ} {a : ℕ → ℂ} (ha : iiUnit a) (hk : 1 ≤ K) {L : ℝ}
    (hl : 10 ≤ L) (he : iiEn K a ≤ 2*L) (hK : 2000000000000*L^3 ≤ (K:ℝ))
    {s t : ℝ} (ht : s ≤ t) :
    t-s ≤ ‖∫ u in s..t,star (iiSum K a u)‖+2*((K:ℝ)/1000000) := by
  let P := iiW K (iiPrim a 0 L) 0
  have h0 : 0 < L := by linarith
  have d (u : ℝ) : HasDerivAt P (iiSum K a u-a 1) u := by
    have h := iiPd K a 0 L u h0
    rw [iiOne hk hl,iiW,zero_mul,show Ei 0 = 1 by simp [Ei],one_mul] at h
    exact h
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=s) (b:=t)
    (f':=fun u => iiSum K a u-a 1) (fun u _ => d u)
    (((iiCont K a).sub continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub ((iiCont K a).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const] at eq
  have h1 : ‖a 1‖ = 1 := by
    have h := ha 1 le_rfl
    norm_num at h
    rcases h with h|h <;> linarith [norm_nonneg (a 1)]
  have h2 := norm_sub_le (∫ u in s..t,iiSum K a u) (P t-P s)
  rw [← eq,sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht),h1,mul_one,eq] at h2
  have h3 : (∫ u in s..t,star (iiSum K a u)) = star (∫ u in s..t,iiSum K a u) := by
    rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
    exact integral_conj
  rw [h3,norm_star]
  have hb (u) : ‖P u‖ ≤ (K:ℝ)/1000000 := iiEnd (iiEP h0 he 0) hK _ _
  linarith only [h2,norm_sub_le (P t) (P s),hb s,hb t]

private def iiG0 (x : ℝ) := if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
private def iiG (t h : ℝ) (j : ℕ) (u : ℝ) := iiG0 ((u-t)/h-(j:ℝ)-1/2)
private def iiM (f : ℝ → ℂ) (t h : ℝ) (j : ℕ) := ∫ u : ℝ,iiG t h j u*‖f u‖^2
private def iiZ (f : ℝ → ℂ) (t h : ℝ) (j : ℕ) := ∫ u : ℝ,(iiG t h j u:ℂ)*(f u)^2
private def iiO (f : ℝ → ℂ) (t h : ℝ) (j : ℕ) :=
  ∫ u : ℝ,iiG t h j u*iiG t h (j+1) u*‖f u‖^2
private def iiX (t h : ℝ) (j : ℕ) := t+(j:ℝ)*h
private def iiB (b : ℕ → ℝ) (t h : ℝ) (j : ℕ) (u : ℝ) :=
  b j+(u-iiX t h j)/h*(b (j+1)-b j)
private def iiErr (f : ℝ → ℂ) (b : ℕ → ℝ) (t h : ℝ) (j : ℕ) (u : ℝ) :=
  ‖f u-Ei (iiB b t h j u)*star (f u)‖^2
private lemma iiGc (t h : ℝ) (j : ℕ) : Continuous (iiG t h j) := by
  have cg : Continuous iiG0 := by
    apply continuous_if_le (continuous_id.abs) continuous_const (by fun_prop) continuousOn_const
    intro y hy
    change |y| = 1 at hy
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hy with rfl|rfl <;>
      simp [Real.cos_pi_div_two,neg_div]
  exact cg.comp (by fun_prop : Continuous (fun u : ℝ => (u-t)/h-(j:ℝ)-1/2))
private lemma iiStep (t h : ℝ) (j : ℕ) : iiX t h (j+1) = iiX t h j+h := by
  unfold iiX;push_cast;ring
private lemma iiHalf {t h u : ℝ} {j : ℕ} (hh : 0 < h)
    (hu : u ∈ Set.Icc (iiX t h j) (iiX t h (j+1))) : 1/2 ≤ iiG t h j u := by
  have h1 := hu.1
  have h2 := hu.2
  rw [iiStep] at h2
  unfold iiX at h1 h2
  have hx : |(u-t)/h-j-1/2| ≤ 1/2 := by
    have ha : (j:ℝ) ≤ (u-t)/h := (le_div_iff₀ hh).mpr (by linarith)
    have hb : (u-t)/h ≤ (j:ℝ)+1 := (div_le_iff₀ hh).mpr (by linarith)
    rw [abs_le];constructor <;> linarith
  unfold iiG iiG0
  generalize (u-t)/h-j-1/2 = x at *
  rw [if_pos (by linarith),Real.cos_sq,show 2*(Real.pi*x/2) = Real.pi*x by ring]
  have hv := mul_le_mul_of_nonneg_left hx Real.pi_pos.le
  have ht := Real.cos_nonneg_of_mem_Icc (x:=Real.pi*x)
    (by rw [Set.mem_Icc,← abs_le,abs_mul,abs_of_pos Real.pi_pos];linarith)
  linarith
private lemma iiErrC {f : ℝ → ℂ} (cf : Continuous f) (b : ℕ → ℝ) (t h : ℝ) (j : ℕ) :
    Continuous (iiErr f b t h j) := by unfold iiErr Ei iiB;fun_prop


set_option maxHeartbeats 1200000 in
private lemma iiPhase (f : ℝ → ℂ) (t h c δ : ℝ) (n : ℕ) (cf : Continuous f)
    (hp : 0 < h) (cp : 0 < c) (cu : c ≤ 1) (dp : 0 ≤ δ) :
    let g := fun x : ℝ => if |x| ≤ 1 then Real.cos (Real.pi*x/2)^2 else 0
    let G := fun (j : ℕ) (u : ℝ) => g ((u-t)/h-(j:ℝ)-1/2)
    let M := fun j => ∫ u : ℝ,G j u*‖f u‖^2
    let Z := fun j => ∫ u : ℝ,(G j u:ℂ)*(f u)^2
    let O := fun j => ∫ u : ℝ,G j u*G (j+1) u*‖f u‖^2
    (∀ j < n,0 < M j ∧ (1-δ)*M j ≤ ‖Z j‖) →
    (∀ j < n-1,c*max (M j) (M (j+1)) ≤ O j) →
    ∃ b : ℕ → ℝ, ∀ j < n-1, |b (j+1)-b j| ≤ 10*Real.sqrt (δ/c) ∧
      (∫ u in iiX t h j..iiX t h (j+1),iiErr f b t h j u) ≤ 408*(δ/c)*M j := by
  intro g G M Z O hm ho
  obtain ⟨b,hb,hor⟩ := liftI Z
  have cg : Continuous g := by
    apply continuous_if_le (continuous_id.abs) continuous_const
      (by fun_prop) continuousOn_const
    intro y hy
    change |y| = 1 at hy
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hy with rfl|rfl <;>
      simp [Real.cos_pi_div_two,neg_div]
  have cG (j) : Continuous (G j) := cg.comp (by fun_prop : Continuous
      (fun u : ℝ => (u-t)/h-(j:ℝ)-1/2))
  have sp (j) : HasCompactSupport (G j) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc : IsCompact (Set.Icc (t+((j:ℝ)-1/2)*h) (t+((j:ℝ)+3/2)*h)))
    intro u hu
    change G j u ≠ 0 at hu
    unfold G g at hu
    split at hu
    next ht =>
      have v := abs_le.mp ht
      constructor
      · have w := (le_div_iff₀ hp).mp (show (j:ℝ)-1/2 ≤ (u-t)/h by linarith)
        linarith
      · have w := (div_le_iff₀ hp).mp (show (u-t)/h ≤ (j:ℝ)+3/2 by linarith)
        linarith
    contradiction
  have pos (j u) : 0 ≤ G j u := by unfold G g;split <;> positivity
  have ub (j u) : G j u ≤ 1 := by
    unfold G g
    split
    · nlinarith [Real.cos_sq_le_one (π*((u-t)/h-j-1/2)/2)]
    · norm_num
  let D (j : ℕ) (u : ℝ) := f u-Ei (b j)*star (f u)
  let E (j : ℕ) (u : ℝ) := G j u * ‖D j u‖^2
  let V (j : ℕ) (u : ℝ) := G j u * ‖f u‖^2
  have iE (j) : Integrable (E j) volume :=
    ((cG j).mul ((cf.sub (continuous_const.mul cf.star)).norm.pow 2)).integrable_of_hasCompactSupport
      ((sp j).mul_right)
  have iV (j) : Integrable (V j) volume :=
    ((cG j).mul (cf.norm.pow 2)).integrable_of_hasCompactSupport (sp j).mul_right
  have en (j) (hj : j < n) : (∫ u,E j u) ≤ 2*δ*M j := by
    let Y := fun u : ℝ => (G j u:ℂ)*(f u)^2
    have cy : Continuous Y := (Complex.continuous_ofReal.comp (cG j)).mul (cf.pow 2)
    have sy : HasCompactSupport Y := by
      apply (sp j).mono
      intro u hu
      exact fun h => hu (by simp [Y,show G j u = 0 from h])
    have iy := (cy.integrable_of_hasCompactSupport sy (μ:=volume)).const_mul (star (Ei (b j)))
    have id (u) : E j u = 2*V j u - 2*(star (Ei (b j))*Y u).re := by
      unfold E D V Y
      rw [residualI,mul_left_comm (star (Ei (b j))) (G j u:ℂ),Complex.re_ofReal_mul]
      ring
    simp_rw [id]
    have iyr : Integrable (fun u => (star (Ei (b j))*Y u).re) volume := iy.re
    rw [integral_sub ((iV j).const_mul 2) (iyr.const_mul 2),integral_const_mul,integral_const_mul]
    have ir : (∫ u, (star (Ei (b j))*Y u).re) = (star (Ei (b j))*Z j).re := by
      exact (integral_re iy).trans (congrArg Complex.re (integral_const_mul _ _))
    rw [ir]
    have eq : star (Ei (b j))*Z j = (‖Z j‖:ℂ) := by
      rw [hb]
      calc
        _ = star (Ei (Z j).arg) * ((‖Z j‖:ℂ)*Ei (Z j).arg) := by rw [argI]
        _ = _ := by rw [mul_left_comm,mul_comm (star _),unitI,mul_one]
    rw [eq,Complex.ofReal_re]
    change 2*M j - 2*‖Z j‖ ≤ _
    linarith [(hm j hj).2]
  let q := δ/c
  have qp : 0 ≤ q := div_nonneg dp cp.le
  have qq : q*c = δ := div_mul_cancel₀ _ cp.ne'
  have gap (j : ℕ) (hj : j < n-1) : |b (j+1)-b j| ≤ 10*Real.sqrt q := by
    let W := fun u : ℝ => G j u * G (j+1) u * ‖f u‖^2
    let a := ‖Ei (b (j+1))-Ei (b j)‖
    have m := (hm j (by omega)).1
    have m' := (hm (j+1) (by omega)).1
    have op : 0 < O j := lt_of_lt_of_le (mul_pos cp (lt_of_lt_of_le m (le_max_left _ _))) (ho j hj)
    have bound : a^2*O j ≤ 4*δ*(M j+M (j+1)) := by
      have pt (u : ℝ) : a^2*W u ≤ 2*E j u+2*E (j+1) u := by
        have e : a^2*‖f u‖^2 ≤ 2*‖D j u‖^2+2*‖D (j+1) u‖^2 := by
          have r := triI (D j u) (D (j+1) u)
          rw [show D j u-D (j+1) u = (Ei (b (j+1))-Ei (b j))*star (f u) by unfold D;ring,
            norm_mul,norm_star,mul_pow] at r
          exact r
        have x : G j u*G (j+1) u ≤ G j u := mul_le_of_le_one_right (pos _ _) (ub _ _)
        have y : G j u*G (j+1) u ≤ G (j+1) u := mul_le_of_le_one_left (pos _ _) (ub _ _)
        unfold W E
        linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg (pos j u) (pos (j+1) u)),
          mul_le_mul_of_nonneg_right x (sq_nonneg ‖D j u‖),mul_le_mul_of_nonneg_right y (sq_nonneg ‖D (j+1) u‖)]
      have h := integral_mono_of_nonneg (μ:=volume) (f:=fun u => a^2*W u)
        (.of_forall fun u => mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (pos _ _) (pos _ _)) (sq_nonneg _)))
        (((iE j).const_mul 2).add ((iE (j+1)).const_mul 2)) (.of_forall pt)
      simp only [Pi.add_apply] at h
      rw [integral_const_mul,integral_add ((iE j).const_mul 2) ((iE (j+1)).const_mul 2),
        integral_const_mul,integral_const_mul] at h
      change a^2*O j ≤ _ at h
      linarith only [h,en j (by omega),en (j+1) (by omega)]
    have a2 : a^2 ≤ 8*q := by
      apply le_of_mul_le_mul_right _ op
      have s : c*(M j+M (j+1)) ≤ 2*O j := by
        linarith only [ho j hj,mul_le_mul_of_nonneg_left (le_max_left (M j) (M (j+1))) cp.le,
          mul_le_mul_of_nonneg_left (le_max_right (M j) (M (j+1))) cp.le]
      rw [← qq] at bound
      linarith only [bound,mul_le_mul_of_nonneg_left s qp]
    refine (hor j).trans ?_
    change 2*a ≤ _
    nlinarith [Real.sq_sqrt qp,Real.sqrt_nonneg q]

  refine ⟨b,fun j hj => ⟨gap j hj,?_⟩⟩
  let A (u : ℝ) := 4*E j u+(400*q)*V j u
  have ia : Integrable A volume := ((iE j).const_mul 4).add ((iV j).const_mul (400*q))
  have an (u) : 0 ≤ A u :=
    by exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pos j u) (sq_nonneg _)))
        (mul_nonneg (by positivity) (mul_nonneg (pos j u) (sq_nonneg _)))
  have pt (u) (hu : u ∈ Set.Icc (iiX t h j) (iiX t h (j+1))) : iiErr f b t h j u ≤ A u := by
    let B := iiB b t h j
    have hu' := hu.2
    rw [iiStep] at hu'
    have h0 : 0 ≤ (u-iiX t h j)/h := div_nonneg (sub_nonneg.mpr hu.1) hp.le
    have h1 : (u-iiX t h j)/h ≤ 1 := (div_le_one hp).mpr (by linarith)
    have hd : |B u-b j| ≤ 10*Real.sqrt q := by
      unfold B iiB
      rw [add_sub_cancel_left,abs_mul,abs_of_nonneg h0]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (gap j hj)
    have d : ‖Ei (B u)-Ei (b j)‖^2 ≤ 100*q := by
      have e := pow_le_pow_left₀ (norm_nonneg _) ((chordI _ _).trans hd) 2
      rw [mul_pow,Real.sq_sqrt qp] at e
      linarith only [e]
    have w := triI (D j u) ((Ei (B u)-Ei (b j))*star (f u))
    rw [show D j u-(Ei (B u)-Ei (b j))*star (f u) = f u-Ei (B u)*star (f u) by unfold D;ring,
      norm_mul,norm_star,mul_pow] at w
    have y : iiErr f b t h j u ≤ 2*‖D j u‖^2+200*q*‖f u‖^2 := by
      change ‖f u-Ei (B u)*star (f u)‖^2 ≤ _
      linarith only [w,mul_le_mul_of_nonneg_right d (sq_nonneg ‖f u‖)]
    have hc : 1/2 ≤ G j u := iiHalf hp hu
    have he : 0 ≤ iiErr f b t h j u := sq_nonneg _
    unfold A E V
    linarith only [mul_le_mul_of_nonneg_left y (pos j u),mul_le_mul_of_nonneg_right hc he]
  have hx : iiX t h j ≤ iiX t h (j+1) := by rw [iiStep];linarith
  rw [intervalIntegral.integral_of_le hx,← integral_Icc_eq_integral_Ioc]
  refine (integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) ia.integrableOn
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall pt))).trans ?_
  refine (setIntegral_le_integral ia (.of_forall an)).trans ?_
  unfold A
  rw [integral_add ((iE j).const_mul 4) ((iV j).const_mul (400*q)),integral_const_mul,integral_const_mul]
  change 4*(∫ u,E j u)+400*q*M j ≤ 408*q*M j
  have dq : δ ≤ q := by nlinarith [qq]
  linarith only [en j (by omega),mul_le_mul_of_nonneg_right dq (hm j (by omega)).1.le]

private lemma iiSupp {t h u : ℝ} {j : ℕ} (he : iiG t h j u ≠ 0) :
    |(u-t)/h-(j:ℝ)-1/2| ≤ 1 := by
  unfold iiG iiG0 at he
  split at he
  · assumption
  contradiction
private lemma iiWeight (t h u : ℝ) (m : ℕ) : (∑ j ∈ range m,iiG t h j u) ≤ 3 := by
  let S := (range m).filter fun j => iiG t h j u ≠ 0
  have hc : S.card ≤ 3 := by
    by_cases hs : S.Nonempty
    · let i := S.min' hs
      let j := S.max' hs
      have hi : i ∈ S := S.min'_mem hs
      have hj : j ∈ S := S.max'_mem hs
      have hsub : S ⊆ Icc i j := fun n hn => mem_Icc.mpr ⟨S.min'_le _ hn,S.le_max' _ hn⟩
      have ht := card_le_card hsub
      rw [Nat.card_Icc] at ht
      have ha := abs_le.mp (iiSupp (mem_filter.mp hi).2)
      have hb := abs_le.mp (iiSupp (mem_filter.mp hj).2)
      have hij : j ≤ i+2 := by exact_mod_cast (show (j:ℝ) ≤ i+2 by linarith)
      omega
    rw [not_nonempty_iff_eq_empty.mp hs,card_empty];omega
  calc
    _ = ∑ j ∈ S,iiG t h j u := by
      symm;refine sum_subset (filter_subset _ _) fun j hj hn => ?_
      exact not_not.mp fun he => hn (mem_filter.mpr ⟨hj,he⟩)
    _ ≤ ∑ _j ∈ S,(1:ℝ) := by
      refine sum_le_sum fun j _ => ?_
      unfold iiG iiG0;split
      · exact Real.cos_sq_le_one _
      · norm_num
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_one];exact_mod_cast hc


private lemma iiMass {f : ℝ → ℂ} (cf : Continuous f) (t : ℝ) {h : ℝ} (hp : 0 < h) (m : ℕ) :
    (∑ j ∈ range m,iiM f t h j) ≤ 3*(∫ u in t-h..t+((m:ℝ)+1)*h,‖f u‖^2) := by
  let d := t+((m:ℝ)+1)*h
  let I := Set.Icc (t-h) d
  let V (j : ℕ) (u : ℝ) := iiG t h j u*‖f u‖^2
  have hi : t-h ≤ d := by unfold d;nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  have cv (j : ℕ) : Continuous (V j) := (iiGc _ _ _).mul (cf.norm.pow 2)
  have he (j : ℕ) (hj : j ∈ range m) : iiM f t h j = ∫ u in I,V j u := by
    symm;apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    suffices hz : iiG t h j u = 0 by simp [V,hz]
    by_contra hz
    have hh := abs_le.mp (iiSupp hz)
    have h1 : (j:ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hj
    have h2 : -1 ≤ (u-t)/h := by linarith [Nat.cast_nonneg (α:=ℝ) j]
    have h3 : (u-t)/h ≤ m+1 := by linarith
    apply hu
    unfold I d
    exact ⟨by linarith [(le_div_iff₀ hp).mp h2],by linarith [(div_le_iff₀ hp).mp h3]⟩
  rw [sum_congr rfl he,← integral_finsetSum (f:=V) _ (fun j _ => (cv j).integrableOn_Icc),
    intervalIntegral.integral_of_le hi,← integral_Icc_eq_integral_Ioc,← integral_const_mul]
  refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop : Continuous
    (fun u => ∑ j ∈ range m,V j u))) ((continuous_const.mul (cf.norm.pow 2)).integrableOn_Icc)
      measurableSet_Icc ?_
  intro u _
  unfold V
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (iiWeight _ _ _ _) (sq_nonneg _)


private def iiU (b : ℕ → ℝ) (t h : ℝ) (j : ℕ) (u : ℝ) := Ei (-iiB b t h j u)
private def iiDu (b : ℕ → ℝ) (t h : ℝ) (j : ℕ) (u : ℝ) :=
  iiU b t h j u * (Complex.I*((-((b (j+1)-b j)/h):ℝ):ℂ))
private lemma iiUd (b : ℕ → ℝ) (t h : ℝ) (j : ℕ) (u : ℝ) :
    HasDerivAt (iiU b t h j) (iiDu b t h j u) u := by
  apply iiD
  have hd := (((((hasDerivAt_id' u).sub_const (iiX t h j)).div_const h).mul_const
    (b (j+1)-b j)).const_add (b j)).neg
  rw [show -((b (j+1)-b j)/h) = -(1/h*(b (j+1)-b j)) by ring]
  exact hd
private lemma iiUn (b : ℕ → ℝ) (t h : ℝ) (j : ℕ) (u : ℝ) : ‖iiU b t h j u‖ = 1 := neI _
private lemma iiUc (b : ℕ → ℝ) (t h : ℝ) (j : ℕ) : Continuous (iiU b t h j) :=
  continuous_iff_continuousAt.mpr fun u => (iiUd b t h j u).continuousAt
private lemma iiDuC (b : ℕ → ℝ) (t h : ℝ) (j : ℕ) : Continuous (iiDu b t h j) :=
  (iiUc _ _ _ _).mul continuous_const
private lemma iiUdN {b : ℕ → ℝ} {h D : ℝ} {j : ℕ} (hh : 1 ≤ h)
    (hb : |b (j+1)-b j| ≤ D) (t u : ℝ) : ‖iiDu b t h j u‖ ≤ D := by
  rw [iiDu,norm_mul,iiUn,one_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_neg,abs_div,abs_of_pos (by linarith : 0 < h)]
  exact (div_le_self (abs_nonneg _) hh).trans hb
private lemma iiRef (K : ℕ) (a : ℕ → ℂ) (ω : ℝ) (b : ℕ → ℝ) (t h : ℝ) (j : ℕ) (u : ℝ) :
    ‖star (iiSum K a u)-iiU b t h j u * iiW K a (2*ω) u‖^2 = iiErr (iiW K a ω) b t h j u := by
  let B := iiB b t h j u
  have he : (Ei (-B)*Ei (ω*u))*(iiW K a ω u-Ei B*star (iiW K a ω u)) =
      iiU b t h j u * iiW K a (2*ω) u-star (iiSum K a u) := by
    rw [iiW,iiW,iiU,star_mul,show 2*ω*u = ω*u+ω*u by ring,addI]
    change (Ei (-B)*_)*(_-_) = Ei (-B)*_ - _
    have h1 : Ei (-B)*Ei B = 1 := by rw [← addI,neg_add_cancel];simp [Ei]
    linear_combination - (Ei (ω*u)*star (Ei (ω*u))*star (iiSum K a u))*h1 -
      star (iiSum K a u)*unitI (ω*u)
  rw [norm_sub_rev,← he,norm_mul,norm_mul,neI,neI,one_mul,one_mul]
  rfl

private def iiCost (D : ℝ) (Q P : ℝ → ℂ) (u : ℝ) :=
  (1/4+D)+10*‖Q u‖^2+D*‖P u‖^2
private lemma iiCostC {D : ℝ} {Q P : ℝ → ℂ} (hQ : Continuous Q) (hP : Continuous P) :
    Continuous (iiCost D Q P) := by unfold iiCost;fun_prop
private lemma iiPt {a x y z u v : ℂ} {D : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ D) :
    ‖a-(v*z+u*(x-y))‖ ≤ (1/4+D)+10*‖y‖^2+D*‖z‖^2+10*‖a-u*x‖^2 := by
  have hd := (norm_nonneg v).trans hv
  rw [show a-(v*z+u*(x-y)) = (a-u*x+u*y)-v*z by ring]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_mul,hu,one_mul,norm_mul]
  nlinarith only [sq_nonneg (10*‖a-u*x‖-1),sq_nonneg (10*‖y‖-1),
    mul_le_mul_of_nonneg_right hv (norm_nonneg z),
    mul_nonneg hd (sq_nonneg (‖z‖-1)),mul_nonneg hd (norm_nonneg z)]


private def iiEdge (b : ℕ → ℝ) (t h : ℝ) (P : ℝ → ℂ) (j : ℕ) :=
  Ei (-(b j))*P (iiX t h j)
set_option maxHeartbeats 800000 in
private lemma iiCell {K : ℕ} {a : ℕ → ℂ} {ω t h L D : ℝ} {b : ℕ → ℝ} {j : ℕ}
    (hh : 1 ≤ h) (hl : 0 < L) (hd : |b (j+1)-b j| ≤ D) :
    let P := iiW K (iiPrim a (2*ω) L) (2*ω)
    let Q := iiW K (iiLow a (2*ω) L) (2*ω)
    let x := iiX t h
    let R := iiEdge b t h P
    ‖(∫ u in x j..x (j+1),star (iiSum K a u))-(R (j+1)-R j)‖ ≤
      (∫ u in x j..x (j+1),iiCost D Q P u)+10*(∫ u in x j..x (j+1),iiErr (iiW K a ω) b t h j u) := by
  intro P Q x R
  let F := iiW K a (2*ω)
  let U := iiU b t h j
  let V := iiDu b t h j
  let T := fun u => V u * P u + U u*(F u-Q u)
  have cP : Continuous P := iiWc _ _ _
  have cQ : Continuous Q := iiWc _ _ _
  have cT : Continuous T :=
    ((iiDuC _ _ _ _).mul cP).add ((iiUc _ _ _ _).mul ((iiWc _ _ _).sub cQ))
  have dT (u) : HasDerivAt (fun y => U y*P y) (T u) u :=
    (iiUd b t h j u).mul (iiPd K a (2*ω) L u hl)
  have hh' : 0 < h := by linarith
  have sub : (∫ u in x j..x (j+1),T u) = R (j+1)-R j := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => dT u) (cT.intervalIntegrable _ _)]
    have he : U (x (j+1)) = Ei (-b (j+1)) := by
      unfold U x iiU iiB
      rw [iiStep,add_sub_cancel_left,div_self hh'.ne',one_mul,add_sub_cancel]
    have hs : U (x j) = Ei (-b j) := by simp [U,x,iiU,iiB]
    rw [he,hs];rfl
  have hx : x j ≤ x (j+1) := by unfold x;rw [iiStep];linarith
  have cf : Continuous (fun u => star (iiSum K a u)) := (iiCont K a).star
  have ci := iiCostC (D:=D) cQ cP
  have ce := (iiErrC (iiWc K a ω) b t h j).const_mul 10
  rw [← sub,← intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cT.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
      (ci.intervalIntegrable _ _) (ce.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_integral_norm hx).trans
    (intervalIntegral.integral_mono_on hx ((cf.sub cT).norm.intervalIntegrable _ _)
      ((ci.add ce).intervalIntegrable _ _) ?_)
  intro u _
  unfold T iiCost
  rw [← iiRef]
  exact iiPt (iiUn b t h j u) (iiUdN hh hd t u)

set_option maxHeartbeats 800000 in
private lemma iiJoin {K m : ℕ} {a : ℕ → ℂ} {ω t h L D E : ℝ} {b : ℕ → ℝ}
    (hh : 1 ≤ h) (hl : 0 < L)
    (he : ∀ j < m, |b (j+1)-b j| ≤ D ∧
      (∫ u in iiX t h j..iiX t h (j+1),iiErr (iiW K a ω) b t h j u) ≤ E*iiM (iiW K a ω) t h j) :
    let P := iiW K (iiPrim a (2*ω) L) (2*ω)
    let Q := iiW K (iiLow a (2*ω) L) (2*ω)
    let x := iiX t h
    let R := iiEdge b t h P
    ‖(∫ u in x 0..x m,star (iiSum K a u))-(R m-R 0)‖ ≤
      (∫ u in x 0..x m,iiCost D Q P u)+10*E*(∑ j ∈ range m,iiM (iiW K a ω) t h j) := by
  intro P Q x R
  have cf : Continuous (fun u => star (iiSum K a u)) := (iiCont K a).star
  have ci := iiCostC (D:=D) (Q:=Q) (P:=P) (iiWc _ _ _) (iiWc _ _ _)
  rw [← intervalIntegral.sum_integral_adjacent_intervals (a:=x) (n:=m)
        (fun _ _ => cf.intervalIntegrable _ _),← sum_range_sub R m,← sum_sub_distrib,
      ← intervalIntegral.sum_integral_adjacent_intervals (a:=x) (n:=m)
        (fun _ _ => ci.intervalIntegrable _ _),mul_sum,← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  obtain ⟨hd,hr⟩ := he j (mem_range.mp hj)
  refine (iiCell (a:=a) (K:=K) (ω:=ω) (t:=t) hh hl hd).trans (add_le_add le_rfl ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hr (by norm_num)

private lemma iiBound {K : ℕ} {a : ℕ → ℂ} {C s t L w D : ℝ}
    (hm : iiMean C) (hc : 1 ≤ C) (hk : 1 ≤ K) (ht : s < t) (hlen : t-s ≤ 100*(K:ℝ))
    (he : iiEn K a ≤ 2*L) (hq : iiEn K (iiLow a w L) ≤ 24/L)
    (hl : 10 ≤ L) (hd : D = 60/L^4) :
    let P := iiW K (iiPrim a w L) w
    let Q := iiW K (iiLow a w L) w
    (∫ u in s..t,iiCost D Q P u) ≤ (t-s)/2 + 360*C*K/L := by
  intro P Q
  have h0 : 0 < L := by linarith
  have hd0 : 0 ≤ D := by rw [hd];positivity
  have hd1 : D ≤ 1/4 := by
    rw [hd,div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hl 4]
  have hi : 0 ≤ C*(K:ℝ) := mul_nonneg (by linarith) (by positivity)
  have hq' : (∫ u in s..t,‖Q u‖^2) ≤ C*K*(24/L) := by
    unfold Q;simp_rw [iiWn]
    exact (hm _ _ _ _ hk ht hlen).trans (mul_le_mul_of_nonneg_left hq hi)
  have hp' : (∫ u in s..t,‖P u‖^2) ≤ C*K*(2*L^3) := by
    unfold P;simp_rw [iiWn]
    exact (hm _ _ _ _ hk ht hlen).trans (mul_le_mul_of_nonneg_left (iiEP h0 he w) hi)
  have iq : Continuous (fun u => 10*‖Q u‖^2) := ((iiWc _ _ _).norm.pow 2).const_mul 10
  have ip : Continuous (fun u => D*‖P u‖^2) := ((iiWc _ _ _).norm.pow 2).const_mul D
  unfold iiCost
  rw [intervalIntegral.integral_add ((show Continuous (fun u => 1/4+D+10*‖Q u‖^2) from continuous_const.add iq).intervalIntegrable _ _)
        (ip.intervalIntegrable _ _),intervalIntegral.integral_add intervalIntegrable_const
        (iq.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have h2 : D*(C*K*(2*L^3)) = 120*C*K/L := by rw [hd];field_simp;ring
  have h3 : 10*(C*K*(24/L)) = 240*C*K/L := by ring
  have h4 : 360*C*K/L = 120*C*K/L+240*C*K/L := by ring
  linarith only [h2,h3,h4,mul_le_mul_of_nonneg_left hp' hd0,
    mul_le_mul_of_nonneg_left hd1 (sub_nonneg.mpr ht.le),hq']

private lemma iiSmall {L C K M : ℝ} (hl : 10 ≤ L) (hc : 1 ≤ C) (hk : 0 ≤ K)
    (hu : 1000000000000*C ≤ L) (hm : M ≤ 6*C*K*L) :
    360*C*K/L+10*(408*((1/L^8)/(1/32)))*M ≤ K/100000 := by
  have hp : 0 < L := by linarith
  have h1 : 10*(408*((1/L^8)/(1/32)))*(6*C*K*L) = 783360*C*K/L^7 := by
    field_simp;ring
  have h2 : 783360*C*K/L^7 ≤ 783360*C*K/L := by
    have ho : 0 ≤ C := by linarith
    exact div_le_div_of_nonneg_left (by positivity) hp
      (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 1 ≤ 7))
  have h3 : 360*C*K/L+783360*C*K/L ≤ K/100000 := by
    rw [← add_div,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hu hk,mul_nonneg (by linarith : 0 ≤ C) hk]
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ 10*(408*((1/L^8)/(1/32))))]
private lemma iiGap {L d : ℝ} (hl : 0 < L) (h : d ≤ 10*Real.sqrt ((1/L^8)/(1/32))) :
    d ≤ 60/L^4 := by
  have h1 : Real.sqrt ((1/L^8)/(1/32)) ≤ 6/L^4 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    field_simp
    <;> norm_num
  exact h.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 10)).trans_eq (by ring))

set_option maxHeartbeats 1200000 in
private lemma iiContra {K n : ℕ} {a : ℕ → ℂ} {C t h L ω : ℝ}
    (hm : iiMean C) (hc : 1 ≤ C) (ha : iiUnit a)
    (hk : 1000 ≤ K) (hL : L = Real.log K) (hl : 10 ≤ L) (hK : L ≤ K)
    (hu : 1000000000000*C ≤ L) (hk' : 2000000000000*L^3 ≤ (K:ℝ))
    (hx : (K:ℝ)/4 ≤ Real.exp (2*ω)) (hy : Real.exp (2*ω) ≤ (K:ℝ)/2)
    (hh : 1 ≤ h) (hh' : h ≤ 20) (hn : (K:ℝ)/1000 ≤ ((n-1:ℕ):ℝ)) (hn' : n ≤ K) :
    let f := iiW K a ω
    let M := iiM f t h
    let Z := iiZ f t h
    let O := iiO f t h
    (∀ j < n,0 < M j ∧ (1-1/L^8)*M j ≤ ‖Z j‖) →
    (∀ j < n-1,(1/32)*max (M j) (M (j+1)) ≤ O j) → False := by
  intro f M Z O h1 h2
  have hk1 : 1 ≤ K := by omega
  have hkr : 1000 ≤ (K:ℝ) := by exact_mod_cast hk
  have h0 : 0 < L := by linarith
  have hp : 0 < h := by linarith
  have cf : Continuous f := iiWc _ _ _
  obtain ⟨b,hb⟩ := iiPhase f t h (1/32) (1/L^8) n cf hp (by norm_num)
    (by norm_num) (by positivity) h1 h2
  let m := n-1
  let x := iiX t h
  let D := 60/L^4
  let E := 408*((1/L^8)/(1/32))
  let P := iiW K (iiPrim a (2*ω) L) (2*ω)
  let Q := iiW K (iiLow a (2*ω) L) (2*ω)
  let R := iiEdge b t h P
  have he := iiEn0 ha hL (by linarith)
  have hq := iiELow ha hl hK hx hy
  have hmk : (m:ℝ) ≤ K := by exact_mod_cast (show m ≤ K by unfold m;omega)
  have hml : (K:ℝ)/1000 ≤ m := hn
  have hlen : (K:ℝ)/1000 ≤ x m-x 0 := by
    simp only [x,iiX,Nat.cast_zero,zero_mul,add_zero,add_sub_cancel_left]
    nlinarith
  have hlen' : x m-x 0 ≤ 100*(K:ℝ) := by
    simp only [x,iiX,Nat.cast_zero,zero_mul,add_zero,add_sub_cancel_left]
    nlinarith
  have ht : x 0 < x m := by linarith
  have hmass : (∑ j ∈ range m,M j) ≤ 6*C*K*L := by
    refine (iiMass cf t hp m).trans ?_
    unfold f
    simp_rw [iiWn]
    have hv := hm K a (t-h) (t+((m:ℝ)+1)*h) hk1 (by nlinarith)
      (by nlinarith)
    have hc0 : 0 ≤ C := by linarith
    linarith only [hv,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C*(K:ℝ))]
  have small := iiSmall hl hc (Nat.cast_nonneg K) hu hmass
  have hj : ‖(∫ u in x 0..x m,star (iiSum K a u))-(R m-R 0)‖ ≤
      (∫ u in x 0..x m,iiCost D Q P u)+10*E*(∑ j ∈ range m,M j) :=
    iiJoin (b:=b) (a:=a) (K:=K) (ω:=ω) (t:=t) (m:=m) (D:=D) (E:=E)
      hh h0 fun j h => ⟨iiGap h0 (hb j h).1,(hb j h).2⟩
  have hcost : (∫ u in x 0..x m,iiCost D Q P u) ≤ (x m-x 0)/2+360*C*K/L :=
    iiBound hm hc hk1 ht hlen' he hq hl rfl
  have hr (j) : ‖R j‖ ≤ (K:ℝ)/1000000 := by
    unfold R iiEdge
    rw [norm_mul,neI,one_mul]
    exact iiEnd (iiEP h0 he (2*ω)) hk' _ _
  have hmain := iiMain ha hk1 hl he hk' ht.le
  have hu' := norm_sub_norm_le (∫ u in x 0..x m,star (iiSum K a u)) (R m-R 0)
  unfold E at hj
  linarith only [hlen,hkr,hmain,hu',hr 0,hr m,norm_sub_le (R m) (R 0),hcost,hj,small]


private lemma iiWidth {K : ℕ} {t : ℝ} (hk : 10000 ≤ K) (ht : 0 < t)
    (he : ⌊Real.sqrt (t/(2*Real.pi))⌋₊ = K) :
    1 ≤ 2*Real.sqrt t/(K:ℝ) ∧ 2*Real.sqrt t/(K:ℝ) ≤ 20 := by
  have hk0 : (0:ℝ) < K := by positivity
  have hk1 : (10000:ℝ) ≤ K := by exact_mod_cast hk
  let y := Real.sqrt (t/(2*Real.pi))
  have ha : (K:ℝ) ≤ y := by rw [← he];exact Nat.floor_le (by positivity)
  have hb : y < (K:ℝ)+1 := by rw [← he];exact Nat.lt_floor_add_one _
  have h1 : y ≤ Real.sqrt t := Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity)).mpr
    (by nlinarith [Real.pi_gt_three]))
  have h2 : Real.sqrt t ≤ 3*y := by
    rw [Real.sqrt_le_iff]
    refine ⟨by unfold y;positivity,?_⟩
    rw [mul_pow,show y^2 = t/(2*Real.pi) from Real.sq_sqrt (by positivity),← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four]
  rw [le_div_iff₀ hk0,div_le_iff₀ hk0]
  constructor <;> linarith
private lemma iiBig (C : ℝ) : ∀ᶠ K : ℕ in atTop, 10000 ≤ K ∧
    10 ≤ Real.log K ∧ Real.log K ≤ K ∧ 1000000000000*C ≤ Real.log K ∧
    2000000000000*Real.log K^3 ≤ (K:ℝ) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hs := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ) < 1/2000000000000)
  filter_upwards [eventually_ge_atTop 10000,
    hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 10),
    hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (1000000000000*C)),
    hn.eventually hs] with K hk hl hu hp
  have h0 : 0 < (K:ℝ) := by positivity
  refine ⟨hk,hl,by linarith [Real.log_le_sub_one_of_pos h0],hu,?_⟩
  simp only [Real.rpow_one,Real.norm_eq_abs,abs_of_pos h0] at hp
  norm_num at hp
  rw [abs_of_pos (by linarith : 0 < Real.log K)] at hp
  linarith

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SI7 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∃ K₀ : ℕ, 1000 ≤ K₀ ∧ ∀ (K : ℕ) (t ω : ℝ), K₀ ≤ K → 0 < t →
(∀ u ∈ Set.Icc t (t+2*Real.sqrt t), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
let X := Real.exp (2*ω)
(K:ℝ)/4 ≤ X → X ≤ (K:ℝ)/2 →
let h := 2*Real.sqrt t/(K:ℝ)
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
let F : ℝ → ℂ := fun u => ∑ n ∈ Finset.Icc 1 K, a n*e (-(Real.log n)*u)/(Real.sqrt n:ℂ)
let f : ℝ → ℂ := fun u => e (ω*u)*F u
let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
let G : ℕ → ℝ → ℝ := fun j u => g ((u-t)/h-(j:ℝ)-1/2)
let M : ℕ → ℝ := fun j => ∫ u : ℝ, G j u*‖f u‖^2
let Z : ℕ → ℂ := fun j => ∫ u : ℝ, (G j u:ℂ)*(f u)^2
let O : ℕ → ℝ := fun j => ∫ u : ℝ, G j u * G (j+1) u * ‖f u‖^2
let n := ⌊X/100⌋₊
¬ ∃ r : ℕ, 1 ≤ r ∧ r+n ≤ K-1 ∧
 (∀ j ∈ Finset.Ico r (r+n), 0 < M j ∧ (1-1/Real.log K^8)*M j ≤ ‖Z j‖) ∧
 (∀ j ∈ Finset.Ico r (r+n-1), max (M j) (M (j+1)) ≤ 32*O j)) := by
  intro e
  obtain ⟨C,hc,hm⟩ := iiMeanEx Conjectures.Goldbach.MontgomeryVaughan1974HilbertInequalityDirichletPolynomials
  obtain ⟨k,hk⟩ := eventually_atTop.mp (iiBig C)
  refine ⟨k,by have := (hk k le_rfl).1;omega,?_⟩
  intro K t ω hK ht hcut X hx hy h a ha _ F f g G M Z O n hbad
  obtain ⟨r,hr,hr',h1,h2⟩ := hbad
  obtain ⟨hk0,hl,hlk,hu,hpow⟩ := hk K hK
  have hkr : (10000:ℝ) ≤ K := by exact_mod_cast hk0
  obtain ⟨hh,hh'⟩ := iiWidth hk0 ht (hcut t ⟨le_rfl,by linarith [Real.sqrt_nonneg t]⟩)
  have hp : 0 < h := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hh
  let A := fun n : ℕ => a n/(Real.sqrt n:ℂ)
  have hA : iiUnit A := by
    intro i hi
    unfold A
    rw [norm_div,ha i hi,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      div_pow,one_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hf : iiW K A ω = f := by
    funext u
    unfold iiW iiSum f F
    congr 1
    refine sum_congr rfl fun i _ => ?_
    unfold A
    rw [div_mul_eq_mul_div]
    rfl
  let s := t+(r:ℝ)*h
  have hg (j : ℕ) : iiG s h j = G (r+j) := by
    funext u
    change iiG0 ((u-s)/h-j-1/2) = iiG0 ((u-t)/h-((r+j:ℕ):ℝ)-1/2)
    congr 1
    unfold s
    push_cast;field_simp;ring
  have hn : (K:ℝ)/1000 ≤ ((n-1:ℕ):ℝ) := by
    have hf' : X/100 < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have hs : (n:ℝ) ≤ ((n-1:ℕ):ℝ)+1 := by exact_mod_cast (show n ≤ n-1+1 by omega)
    linarith
  refine iiContra (t:=s) (h:=h) hm hc hA (by omega : 1000 ≤ K) rfl hl hlk hu hpow
    (ω:=ω) hx hy hh hh' hn (by omega) ?_ ?_
  · intro j hj
    unfold iiM iiZ
    rw [hf,hg]
    exact h1 (r+j) (mem_Ico.mpr ⟨by omega,by omega⟩)
  intro j hj
  unfold iiM iiO
  rw [hf,hg,hg (j+1),← Nat.add_assoc]
  have hv := h2 (r+j) (mem_Ico.mpr ⟨by omega,by omega⟩)
  change (1/32)*max (M (r+j)) (M (r+j+1)) ≤ O (r+j)
  linarith only [hv]
