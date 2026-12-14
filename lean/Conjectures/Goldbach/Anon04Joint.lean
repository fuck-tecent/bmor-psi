import Mathlib
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianPNT

/-!
Uniform concentration estimates for the number of prime factors of two
neighboring Gaussian norms. The arithmetic, disk discrepancy estimate and
prime number estimates come from GaussianChenRepresentation.

Order the prime factors of z(z+1) by norm and stop at a small power of X.
If a small prime is left over, the selected part must already be large.
A tilted Euler weight makes its contribution summable over the scales.
On each scale we square a sum of centered local tests over squarefree
products. The Chinese remainder theorem cancels the off-diagonal main
terms. A Fourier coefficient bound on each of the two tilted measures
then supplies the required concentration, uniformly in the target.
-/

namespace AnonFourJointGA
noncomputable section
open GaussianChen Finset Real
open scoped Classical

def atomW (Y : ℝ) (d : GaussianInt) : ℝ :=
  1 / (gnorm d : ℝ) * exp (log (gnorm d : ℝ) / (16 * log Y)) *
    ∏ p ∈ gPrimeFactors d, (1+2/(gnorm p : ℝ))

def atomP (Y : ℝ) := gPrimaryPrimes ⌊Y⌋₊
def aq (p : GaussianInt) : ℝ := 1 / (gnorm p : ℝ)
def ar (Y : ℝ) (p : GaussianInt) : ℝ := log (gnorm p : ℝ) / (16 * log Y)
def abad (p : GaussianInt) : ℝ := if (gnorm p).Prime then 0 else aq p

lemma atomP_mem {Y : ℝ} {p : GaussianInt} (hp : p ∈ atomP Y) :
    IsPrimaryPrime p ∧ (gnorm p : ℝ) ≤ Y :=
  ⟨(mem_gPrimaryPrimes.mp hp).1, by
    obtain ⟨h,hn⟩ := mem_gPrimaryPrimes.mp hp
    have h2 := gnorm_prime_ge_two h.2
    exact (Nat.le_floor_iff (by
      by_contra! hY
      rw [Nat.floor_of_nonpos hY.le] at hn
      omega)).mp hn⟩

private lemma aTheta : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → gTheta n ≤ C * n := by
  obtain ⟨C,hC,h⟩ := gTheta_error 1 zero_lt_one
  refine ⟨1+C/log 2, by positivity, ?_⟩
  intro n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := (abs_le.mp (h n hn)).2
  rw [Real.rpow_one] at h1
  have h2 := div_le_div_of_nonneg_left (show 0 ≤ C * n by positivity)
    (show 0 < log 2 by positivity) (log_le_log (by norm_num) hn')
  rw [add_mul, div_mul_eq_mul_div]
  linarith [h1.trans h2]

private lemma ap_eq (n : ℕ) : gPrimaryPrimes n = gPrimeAnnulus 2 (n+1) := by
  simp only [gPrimeAnnulus, Nat.add_sub_cancel]
  exact (filter_true_of_mem (fun p hp => gnorm_prime_ge_two (mem_gPrimaryPrimes.mp hp).1.2)).symm

lemma alog_le : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∑ p ∈ gPrimaryPrimes n, log (gnorm p : ℝ) / (gnorm p : ℝ) ≤ C * (1 + log n) := by
  obtain ⟨C,hC,h⟩ := aTheta
  refine ⟨C,hC,?_⟩
  intro n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let f := fun n : ℕ => log (n : ℝ) / (n : ℝ)
  change ∑ p ∈ gPrimaryPrimes n, f (gnorm p) ≤ _
  rw [ap_eq, sum_gPrimeAnnulus_eq_stieltjes 2 (n+1) le_rfl (by omega) f,
      show Ico 2 (n+1) = Icc 2 n by ext k; simp]
  have hr : (∑ i ∈ Icc 2 n, (gTheta i - gTheta (i-1)) * (f i / log (i : ℝ))) =
      ∑ i ∈ Icc 2 n, (gTheta i - gTheta (i-1)) * (1/(i:ℝ)) := by
    refine sum_congr rfl fun i hi => ?_
    have hi' : (2:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    have hip : 0 < (i:ℝ) := by linarith
    have hil := log_pos (show (1:ℝ) < i by linarith)
    dsimp [f]
    field_simp
  rw [hr, abel_sum_diff gTheta (fun i => 1/(i:ℝ)) (by decide : 1 ≤ 2) hn]
  simp only [show (2:ℕ)-1=1 by decide, gTheta_one, zero_mul, sub_zero]
  have hh : (∑ i ∈ Ico 2 n, gTheta i * (1/(i:ℝ)-1/((i+1:ℕ):ℝ))) ≤
      C * (log (n : ℝ) - log 2) := by
    have ht : (∑ i ∈ Ico 2 n, (log ((i+1:ℕ) : ℝ) - log (i:ℝ))) =
        log (n : ℝ) - log 2 := by
      simpa using sum_Ico_sub (fun i : ℕ => log (i:ℝ)) hn
    rw [← ht, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi' : (2:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
    have hip : 0 < (i:ℝ) := by linarith
    push_cast
    have hl := log_le_sub_one_of_pos (show 0 < (i : ℝ) / (i+1) by positivity)
    rw [log_div hip.ne' (by positivity)] at hl
    calc
      _ ≤ C*i * (1/(i:ℝ) - 1/(i+1)) :=
        mul_le_mul_of_nonneg_right (h i (mem_Ico.mp hi).1)
          (sub_nonneg.mpr (one_div_le_one_div_of_le hip (by linarith)))
      _ = C * (1 - (i : ℝ) / (i+1)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hC.le
  have hn0 : 0 < (n:ℝ) := by linarith
  have h1 : gTheta n * (1/(n:ℝ)) ≤ C := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_iff₀ hn0).mpr (h n hn)
  linarith only [hh, h1, mul_pos hC (show 0 < log 2 by positivity)]

private lemma abad_le (n : ℕ) (hn : 2 ≤ n) : ∑ p ∈ gPrimaryPrimes n, abad p ≤
    ∑' j : ℕ, (1 : ℝ) / (j : ℝ)^2 := by
  let f := fun j : ℕ => if j.Prime then (0 : ℝ) else 1/(j:ℝ)
  change ∑ p ∈ gPrimaryPrimes n, f (gnorm p) ≤ _
  rw [sum_gPrimaryPrimes_of_gnorm n f, ite_eq_left hn]
  have hz : (∑ q ∈ (range (n+1)).filter (fun q => q.Prime ∧ Nat.mod q 4 = 1), f q) = 0 :=
    sum_eq_zero fun q hq => ite_eq_left (mem_filter.mp hq).2.1
  rw [hz, show f 2 = 0 from ite_eq_left Nat.prime_two, smul_zero, add_zero, zero_add]
  have hs : Summable fun j : ℕ => (1 : ℝ) / (j : ℝ)^2 :=
    summable_one_div_nat_pow.mpr (by decide)
  refine le_trans (sum_le_sum ?_) (hs.sum_le_tsum _ (by intros; positivity))
  intro j _
  dsimp [f]
  split
  · positivity
  · push_cast
    exact le_rfl

lemma atom_log : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y →
    ∑ p ∈ gPrimaryPrimes ⌊Y⌋₊, log (gnorm p : ℝ) / (gnorm p : ℝ) ≤ C * log Y := by
  obtain ⟨C, hC, h⟩ := alog_le
  refine ⟨3*C, by positivity, ?_⟩
  intro Y hY
  have hn : 2 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hY)
  have hs : 0 < (⌊Y⌋₊:ℝ) := by exact_mod_cast (show 0 < ⌊Y⌋₊ by omega)
  have hl := log_le_log (show (0:ℝ) < 2 by norm_num) hY
  refine (h _ hn).trans ?_
  rw [mul_comm (3:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [log_le_log hs (Nat.floor_le (by linarith : 0 ≤ Y)), log_two_gt_d9]) hC.le

lemma atomY_log {Y : ℝ} (hY : 2 ≤ Y) : 1 / 2 ≤ log Y :=
  by linarith [log_two_gt_d9, log_le_log (show 0 < (2:ℝ) by norm_num) hY]

def aU (Y : ℝ) : ℝ := 1 + log (log Y)

lemma aU_pos {Y : ℝ} (hY : 2 ≤ Y) : 0 < aU Y := by
  have h := log_le_log (by norm_num : (0:ℝ) < 1/2) (atomY_log hY)
  rw [log_div (by norm_num) (by norm_num),log_one] at h
  unfold aU
  linarith [log_two_lt_d9]

private lemma atom_inv : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y →
    |(∑ p ∈ atomP Y, aq p) - aU Y| ≤ C := by
  obtain ⟨C, hC, h⟩ := gMertens_sum_inv_error
  refine ⟨C / log 2 + |log (log 2)| + 3, by positivity, ?_⟩
  intro Y hY
  let z := ⌊Y⌋₊+1
  have hz : 2 ≤ z := by
    have hn : 2 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hY)
    exact hn.trans (Nat.le_add_right _ _)
  have hl : Y < (z:ℝ) := by simpa [z] using Nat.lt_floor_add_one Y
  have h2 : (z:ℝ) ≤ 2 * Y := by
    dsimp [z]
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ Y)]
  have hy := atomY_log hY
  have hyp : 0 < Y := by linarith
  have hly : 0 < log Y := by linarith
  have hzl := log_le_log hyp hl.le
  have hzu := log_le_log (hyp.trans hl) h2
  rw [log_mul (by norm_num) hyp.ne'] at hzu
  have hLL := log_le_log hly hzl
  have hLL' := log_le_log (hly.trans_le hzl)
    (show log (z:ℝ) ≤ 2 * log Y by linarith [log_le_log (by norm_num) hY])
  rw [log_mul (by norm_num) hly.ne'] at hLL'
  have hm := h 2 z (by decide) hz
  rw [log_div (hly.trans_le hzl).ne' (by positivity)] at hm
  norm_num only [Nat.cast_ofNat] at hm
  unfold atomP aq aU
  rw [ap_eq]
  rw [abs_le] at hm ⊢
  change -_ ≤ (∑ p ∈ gPrimeAnnulus 2 z, 1/(gnorm p:ℝ)) - _ ∧
    (∑ p ∈ gPrimeAnnulus 2 z, 1/(gnorm p:ℝ)) - _ ≤ _
  have hh := abs_le.mp (le_refl |log (log 2)|)
  constructor <;> linarith only [hm, hLL, hLL', hh, log_two_lt_d9]

def atomE (Y : ℝ) (p : GaussianInt) (t : ℝ) : ℝ :=
  aq p * cos t + 2 * abad p + 4 * (ar Y p * aq p) + 100 * aq p ^ 2

lemma atom_sumE : ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y → ∀ t : ℝ,
    ∑ p ∈ atomP Y, atomE Y p t ≤ aU Y * cos t + C := by
  obtain ⟨C,hC,h⟩ := atom_inv
  obtain ⟨D,hD,hd⟩ := atom_log
  refine ⟨C + 2 * (∑' j : ℕ, (1 : ℝ) / (j : ℝ)^2) + 4 * D + 4000, ?_⟩
  intro Y hY t
  have hn : 2 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hY)
  have h1 : (∑ p ∈ atomP Y, aq p) * cos t ≤ aU Y * cos t + C := by
    have hc := mul_le_mul (h Y hY) (abs_cos_le_one t) (abs_nonneg _) (by linarith : 0 ≤ C)
    rw [← abs_mul, sub_mul] at hc
    linarith only [(abs_le.mp hc).2]
  have h2 : ∑ p ∈ atomP Y, aq p ^ 2 ≤ 40 := by
    unfold atomP aq
    rw [ap_eq]
    simp_rw [one_div,inv_pow]
    have hh := sum_gPrimeAnnulus_inv_sq_le 2 (⌊Y⌋₊+1) (by decide) (by omega)
    norm_num at hh
    exact hh
  have h3 : ∑ p ∈ atomP Y, ar Y p * aq p ≤ D := by
    have hl : 0 < log Y := by linarith [atomY_log hY]
    have heq (p : GaussianInt) : ar Y p * aq p =
        (log (gnorm p:ℝ) / (gnorm p:ℝ)) / (16 * log Y) := by
      rw [ar, aq]
      ring
    simp_rw [heq, ← sum_div]
    exact (div_le_iff₀ (by positivity)).mpr
      ((hd Y hY).trans (by nlinarith [mul_pos hD hl]))
  simp only [atomE,sum_add_distrib,← sum_mul,← mul_sum]
  have hb : ∑ p ∈ atomP Y, abad p ≤ _ := abad_le _ hn
  linarith only [h1, h2, h3, hb]

end
end AnonFourJointGA

namespace AnonFourJointGA
noncomputable section
open GaussianChen Finset Real
open scoped Classical

open ArithmeticFunction

def aPhase (j : ℤ) (t : ℝ) : ℂ := Complex.exp (j * Complex.I * t)

lemma aPhase_norm (j : ℤ) (t : ℝ) : ‖aPhase j t‖ = 1 := by
  simp [aPhase,Complex.norm_exp]

lemma aPhase_add (j k : ℤ) (t : ℝ) :
    aPhase (j+k) t = aPhase j t * aPhase k t := by
  simp [aPhase, add_mul, Complex.exp_add]

def aBase (Y : ℝ) (p : GaussianInt) : ℝ := aq p * exp (ar Y p)
def aCoef (Y : ℝ) (p : GaussianInt) (i : ℕ) : ℝ :=
  (aBase Y p)^i * (if i = 0 then 1 else 1+2*aq p)

lemma aCoef_nonneg (Y : ℝ) (p : GaussianInt) (i : ℕ) : 0 ≤ aCoef Y p i := by
  unfold aCoef aBase aq
  split <;> positivity

def aPower (p : GaussianInt) (i : ℕ) : ℕ := i * cardFactors (gnorm p)
def aTerm (Y : ℝ) (p : GaussianInt) (i : ℕ) (t : ℝ) : ℂ :=
  (aCoef Y p i : ℂ) * aPhase (aPower p i : ℤ) t

lemma aTerm_norm (Y : ℝ) (p : GaussianInt) (i : ℕ) (t : ℝ) :
    ‖aTerm Y p i t‖ = aCoef Y p i := by
  rw [aTerm, norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (aCoef_nonneg _ _ _),
      aPhase_norm,mul_one]

private lemma aRange {Y : ℝ} (hY : 2 ≤ Y) {p : GaussianInt} (hp : p ∈ atomP Y) :
    0 ≤ aq p ∧ aq p ≤ 1/2 ∧ 0 ≤ ar Y p ∧ ar Y p ≤ 1/16 := by
  have hn : (2:ℝ) ≤ gnorm p := by exact_mod_cast gnorm_prime_ge_two (atomP_mem hp).1.2
  have hl : 0 < log Y := by linarith [atomY_log hY]
  refine ⟨by unfold aq; positivity, one_div_le_one_div_of_le (by norm_num) hn,
    div_nonneg (log_nonneg (by linarith)) (by positivity),?_⟩
  rw [ar,div_le_iff₀ (by positivity)]
  linarith [log_le_log (by linarith : 0 < (gnorm p:ℝ)) (atomP_mem hp).2]

private lemma aBase_bounds {Y : ℝ} (hY : 2 ≤ Y) {p : GaussianInt} (hp : p ∈ atomP Y) :
    aq p ≤ aBase Y p ∧ aBase Y p ≤ 5/4 * aq p ∧
    aBase Y p ≤ aq p * (1 + 2*ar Y p) := by
  obtain ⟨hq,_,hr,hr'⟩ := aRange hY hp
  have h : exp (ar Y p) ≤ 1 + 2*ar Y p := by
    refine (exp_bound_div_one_sub_of_interval hr (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact ⟨le_mul_of_one_le_right hq (one_le_exp_iff.mpr hr),
    mul_comm (5/4 : ℝ) (aq p) ▸
      mul_le_mul_of_nonneg_left (by linarith : exp (ar Y p) ≤ 5/4) hq,
    mul_le_mul_of_nonneg_left h hq⟩

private lemma aGeom (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 5/8) (n : ℕ) :
    ∑ i ∈ range n, w^i ≤ 3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_zero, pow_succ, ← sum_mul]
    nlinarith

private lemma aTail {Y : ℝ} (hY : 2 ≤ Y) {p : GaussianInt} (hp : p ∈ atomP Y)
    (t : ℝ) (n : ℕ) : ‖∑ i ∈ range n, aTerm Y p (2+i) t‖ ≤ 10 * aq p ^ 2 := by
  obtain ⟨hq,hq',_,_⟩ := aRange hY hp
  obtain ⟨hl,hu,_⟩ := aBase_bounds hY hp
  have hw := hq.trans hl
  calc
    _ ≤ ∑ i ∈ range n, ‖aTerm Y p (2+i) t‖ := norm_sum_le _ _
    _ = (aBase Y p)^2 * (∑ i ∈ range n, (aBase Y p)^i) * (1 + 2*aq p) := by
      simp only [aTerm_norm,aCoef,show ∀ i : ℕ, 2+i ≠ 0 by omega, ↓reduceIte,
        pow_add, ← sum_mul, ← mul_sum]
    _ ≤ (5/4 * aq p)^2 * 3 * 2 :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ hw hu 2) (aGeom _ hw (by linarith) _)
        (sum_nonneg (fun _ _ => by positivity)) (by positivity)) (by linarith)
        (by positivity) (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg (aq p)]

private lemma aFirst {Y : ℝ} (hY : 2 ≤ Y) {p : GaussianInt} (hp : p ∈ atomP Y)
    (t : ℝ) : ‖1 + aTerm Y p 1 t‖ ≤
      1 + aq p * cos t + 2 * abad p + 4 * (ar Y p * aq p) + 20 * aq p ^ 2 := by
  obtain ⟨hq,hq',hr,_⟩ := aRange hY hp
  obtain ⟨hl,hu,hb⟩ := aBase_bounds hY hp
  have hc : aCoef Y p 1 = aBase Y p * (1 + 2 * aq p) := by simp [aCoef]
  have hc0 : aq p ≤ aCoef Y p 1 := by
    rw [hc]
    exact hl.trans (le_mul_of_one_le_right (hq.trans hl) (by linarith))
  have hc1 : aCoef Y p 1 ≤ 5/2 * aq p := by
    rw [hc]
    nlinarith
  have hc2 : aCoef Y p 1 - aq p ≤ 2 * (ar Y p * aq p) + 5/2 * aq p ^ 2 := by
    rw [hc]
    nlinarith
  let z := aPhase (aPower p 1 : ℤ) t
  have hz : ‖z‖ = 1 := aPhase_norm _ _
  have hzr : z.re ≤ 1 := (Complex.re_le_norm z).trans hz.le
  have hzr' : aq p * z.re ≤ aq p * cos t + 2 * abad p := by
    by_cases hn : (gnorm p).Prime
    · have he : z.re = cos t := by
        unfold z aPhase aPower
        simp [cardFactors_apply_prime hn, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      rw [he,abad,ite_eq_left hn]
      simp
    · rw [abad,ite_eq_right hn]
      nlinarith [neg_one_le_cos t]
  let w := aTerm Y p 1 t
  have hw : w.re = aCoef Y p 1 * z.re := by simp [w,aTerm,z]
  have hs : ‖1+w‖^2 = 1 + (aCoef Y p 1)^2 + 2*w.re := by
    rw [Complex.sq_norm,Complex.normSq_add,← Complex.sq_norm w,show ‖w‖ = _ from aTerm_norm Y p 1 t]
    simp
  change ‖1+w‖ ≤ _
  have hd := pow_le_pow_left₀ (hq.trans hc0) hc1 2
  have ha : 2 * ‖1+w‖ ≤ 2 + (aCoef Y p 1)^2 + 2*w.re := by
    nlinarith only [hs, sq_nonneg (‖1+w‖-1)]
  rw [hw] at ha
  nlinarith only [ha,hd,hzr',hc2,mul_nonneg (sub_nonneg.mpr hc0)
    (sub_nonneg.mpr hzr),mul_nonneg hr hq,sq_nonneg (aq p)]

lemma aLocal {Y : ℝ} (hY : 2 ≤ Y) {p : GaussianInt} (hp : p ∈ atomP Y)
    (t : ℝ) (n : ℕ) : ‖∑ i ∈ range (2+n), aTerm Y p i t‖ ≤ exp (atomE Y p t) := by
  rw [sum_range_add, sum_range_succ, sum_range_one]
  have h0 : aTerm Y p 0 t = 1 := by simp [aTerm,aCoef,aPhase,aPower]
  rw [h0]
  refine (norm_add_le _ _).trans ?_
  have he := add_one_le_exp (atomE Y p t)
  unfold atomE at *
  linarith only [he,aFirst hY hp t,aTail hY hp t n,sq_nonneg (aq p)]

end
end AnonFourJointGA

namespace AnonFourJointGA
noncomputable section
open GaussianChen Finset Real
open scoped Classical

open MeasureTheory

private lemma aPhase_integral (j : ℤ) :
    (∫ t in -π..π, aPhase j t) = if j = 0 then (↑(2*π:ℝ) : ℂ) else 0 := by
  by_cases h : j = 0
  · simp [h,aPhase, two_mul, sub_neg_eq_add]
  rw [ite_eq_right h]
  unfold aPhase
  rw [integral_exp_mul_complex (by exact mul_ne_zero (Int.cast_ne_zero.mpr h) Complex.I_ne_zero)]
  have he : Complex.exp (↑j * Complex.I * ↑π) =
      Complex.exp (↑j * Complex.I * ↑(-π)) := by
    rw [show (↑j : ℂ) * Complex.I * ↑π =
        (↑j : ℂ) * Complex.I * ↑(-π) + (↑j : ℂ)*(2*↑π*Complex.I) by push_cast; ring,
        Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [he,sub_self,zero_div]

private lemma aExtract {α : Type} (T : Finset α) (A : α → ℝ) (M : α → ℕ) (k : ℕ) :
    (∫ t in -π..π, (∑ x ∈ T, (A x : ℂ) * aPhase (M x) t) * aPhase (-(k:ℤ)) t) =
      (((∑ x ∈ T.filter (fun x => M x = k), A x) * (2 * π) : ℝ) : ℂ) := by
  simp_rw [sum_mul, mul_assoc, ← aPhase_add]
  rw [intervalIntegral.integral_finsetSum]
  · rw [sum_filter]
    push_cast
    refine sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_const_mul, aPhase_integral]
    by_cases hx : M x = k
    · simp [hx]
    · simp [hx, show (M x : ℤ) + -(k:ℤ) ≠ 0 by omega]
  · intro i _
    apply Continuous.intervalIntegrable
    unfold aPhase
    fun_prop

private lemma aCos {t : ℝ} (ht : t ∈ Set.Icc (-π) π) :
    cos t ≤ 1 - 2 / π^2 * t^2 := by
  have h1 : 0 ≤ |t| / 2 := by positivity
  have h2 : |t| / 2 ≤ π / 2 := by
    have h := abs_le.mpr (show -π ≤ t ∧ t ≤ π from ht)
    linarith
  have hs := pow_le_pow_left₀ (by positivity) (mul_le_sin h1 h2) 2
  have hc := cos_two_mul_eq_one_sub (|t|/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), cos_abs] at hc
  rw [show (2 / π * (|t| / 2))^2 = t^2 / π^2 by
    rw [show 2 / π * (|t| / 2) = |t| / π by ring,div_pow,sq_abs]] at hs
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith only [hc,hs]

private lemma aGauss {U : ℝ} (hU : 0 < U) (C : ℝ) :
    (∫ t in -π..π, exp (U * cos t + C)) ≤
    exp (U+C) * (sqrt (π^3 / 2) / sqrt U) := by
  let b := U * 2 / π^2
  have hb : 0 < b := by unfold b; positivity
  have hp : -π ≤ π := by linarith [pi_pos]
  calc
    _ ≤ ∫ t in -π..π, exp (U+C) * exp (-b * t^2) := by
      apply intervalIntegral.integral_mono_on hp
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · intro t ht
        rw [← exp_add,exp_le_exp]
        unfold b
        rw [mul_div_assoc]
        linarith only [mul_le_mul_of_nonneg_left (aCos ht) hU.le]
    _ = exp (U+C) * ∫ t in Set.Ioc (-π) π, exp (-b * t^2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hp]
    _ ≤ exp (U+C) * ∫ t : ℝ, exp (-b * t^2) :=
      mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
        (Filter.Eventually.of_forall (fun _ => (exp_pos _).le))) (exp_pos _).le
    _ = _ := by
      rw [integral_gaussian, show π / b = (π^3/2) / U by
        unfold b
        field_simp]
      rw [sqrt_div (by positivity)]

lemma atom_fourier {α : Type} (T : Finset α) (A : α → ℝ) (M : α → ℕ)
    (Y C : ℝ) (hY : 2 ≤ Y)
    (h : ∀ t : ℝ, ‖∑ x ∈ T, (A x : ℂ) * aPhase (M x) t‖ ≤ exp (aU Y * cos t + C)) :
    (∑ x ∈ T, A x) ≤ exp (1+C) * log Y ∧
    ∀ k : ℕ, (∑ x ∈ T.filter (fun x => M x = k), A x) ≤
      exp (1+C) * (sqrt (π^3/2) / (2*π)) * log Y / sqrt (aU Y) := by
  have h0 : exp (aU Y + C) = exp (1+C)*log Y := by
    rw [aU,add_right_comm,exp_add,exp_log (by linarith [atomY_log hY])]
  constructor
  · have hh := h 0
    simp only [aPhase,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,← Complex.ofReal_sum,
      Complex.norm_real,Real.norm_eq_abs,cos_zero,h0] at hh
    exact le_trans (le_abs_self _) hh
  intro k
  let F := fun t : ℝ => (∑ x ∈ T, (A x : ℂ) * aPhase (M x) t) * aPhase (-(k:ℤ)) t
  have hc : Continuous F := by unfold F aPhase; fun_prop
  have hp : -π ≤ π := by linarith [pi_pos]
  have hi : ‖∫ t in -π..π, F t‖ ≤ exp (aU Y + C) * (sqrt (π^3 / 2) / sqrt (aU Y)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hp).trans
      (le_trans ?_ (aGauss (aU_pos hY) C))
    refine intervalIntegral.integral_mono_on hp (hc.norm.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro t _
    unfold F
    rw [norm_mul,aPhase_norm,mul_one]
    exact h t
  unfold F at hi
  rw [aExtract,Complex.norm_real,Real.norm_eq_abs,h0] at hi
  apply (le_div_iff₀ (show 0 < sqrt (aU Y) from sqrt_pos_of_pos (aU_pos hY))).mpr
  have hh := (le_abs_self _).trans hi
  rw [← mul_div_assoc,le_div_iff₀ (sqrt_pos_of_pos (aU_pos hY))] at hh
  rw [← mul_div_assoc,div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hh]

end
end AnonFourJointGA

namespace AnonFourJointGA
noncomputable section
open GaussianChen Finset Real
open scoped Classical

open ArithmeticFunction

def aVal (Y : ℝ) (d : GaussianInt) : atomP Y → ℕ := fun p => gVal d p.1
def aBox (Y : ℝ) (n : ℕ) : Finset (atomP Y → ℕ) :=
  Fintype.piFinset fun _ => range (2+n)
def aWeight (Y : ℝ) (v : atomP Y → ℕ) : ℝ :=
  ∏ p : atomP Y, aCoef Y p.1 (v p)
def aCount (Y : ℝ) (v : atomP Y → ℕ) : ℕ :=
  ∑ p : atomP Y, aPower p.1 (v p)

lemma aBox_char {Y : ℝ} (hY : 2 ≤ Y) (n : ℕ) (t : ℝ) :
    ‖∑ v ∈ aBox Y n, (aWeight Y v : ℂ) * aPhase (aCount Y v) t‖ ≤
      exp (∑ p ∈ atomP Y, atomE Y p t) := by
  have he : (∑ v ∈ aBox Y n, (aWeight Y v : ℂ) * aPhase (aCount Y v) t) =
      ∏ p : atomP Y, ∑ i ∈ range (2+n), aTerm Y p.1 i t := by
    rw [prod_univ_sum (fun _ : atomP Y => range (2+n)) (fun p i => aTerm Y p.1 i t)]
    refine sum_congr rfl fun v _ => ?_
    unfold aWeight aCount aTerm aPhase
    rw [prod_mul_distrib,Complex.ofReal_prod,Nat.cast_sum,Int.cast_sum,sum_mul,sum_mul,
      Complex.exp_sum]
  rw [he, norm_prod, exp_sum, ← prod_coe_sort (atomP Y) (fun p => exp (atomE Y p t))]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => aLocal hY p.2 t n)

lemma aP_subset {Y : ℝ} {d : GaussianInt}
    (hs : ∀ p ∈ gPrimeFactors d, (gnorm p : ℝ) ≤ Y) :
    gPrimeFactors d ⊆ atomP Y := by
  intro p hp
  exact mem_gPrimaryPrimes.mpr ⟨(mem_gPrimeFactors.mp hp).2.1,Nat.le_floor (hs p hp)⟩

lemma aVal_prod {Y : ℝ} {d : GaussianInt} (hd : IsPrimary d)
    (hs : ∀ p ∈ gPrimeFactors d, (gnorm p : ℝ) ≤ Y) :
    primary (∏ p : atomP Y, p.1 ^ aVal Y d p) = d := by
  have h0 := isPrimary_ne_zero hd
  have he : (∏ p : atomP Y, p.1 ^ aVal Y d p) = ∏ p ∈ gPrimeFactors d, p ^ gVal d p := by
    rw [show
      (∏ p : atomP Y, p.1 ^ aVal Y d p) = ∏ p ∈ atomP Y, p ^ gVal d p from
      prod_coe_sort _ (fun p => p ^ gVal d p)]
    symm
    refine prod_subset (aP_subset hs) fun p hp hnp => ?_
    rw [gVal_eq_zero_of_not_mem h0 (atomP_mem hp).1 hnp,pow_zero]
  rw [he, ← associated_iff_primary_eq.mp (associated_prod_gPrimeFactors d h0),primary_eq_self hd]

lemma aVal_weight {Y : ℝ} {d : GaussianInt} (hd : IsPrimary d)
    (hs : ∀ p ∈ gPrimeFactors d, (gnorm p : ℝ) ≤ Y) :
    aWeight Y (aVal Y d) = atomW Y d := by
  have h0 := isPrimary_ne_zero hd
  have h1 : aWeight Y (aVal Y d) = ∏ p ∈ gPrimeFactors d, aCoef Y p (gVal d p) := by
    rw [aWeight,show
      (∏ p : atomP Y, aCoef Y p.1 (aVal Y d p)) = ∏ p ∈ atomP Y, aCoef Y p (gVal d p) from
      prod_coe_sort _ (fun p => aCoef Y p (gVal d p))]
    symm
    refine prod_subset (aP_subset hs) fun p hp hnp => ?_
    rw [gVal_eq_zero_of_not_mem h0 (atomP_mem hp).1 hnp]
    simp [aCoef]
  have h2 : ∀ p ∈ gPrimeFactors d, (gnorm p : ℝ) ^ gVal d p ≠ 0 := by
    intro p hp
    have h2 := gnorm_prime_ge_two (mem_gPrimeFactors.mp hp).2.1.2
    have hpos : 0 < (gnorm p : ℝ) := by exact_mod_cast (show 0 < gnorm p by omega)
    positivity
  have h3 : (gnorm d : ℝ) = ∏ p ∈ gPrimeFactors d, (gnorm p : ℝ) ^ gVal d p := by
    exact_mod_cast gnorm_eq_prod_gPrimeFactors h0
  rw [h1,atomW,h3,log_prod h2,sum_div,exp_sum,one_div,← prod_inv_distrib,
    ← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨_,hpp,hpd⟩ := mem_gPrimeFactors.mp hp
  have hv := (gVal_pos_iff h0 hpp.2).mpr hpd
  rw [aCoef,ite_eq_right hv.ne',aBase,mul_pow,log_pow,mul_div_assoc,exp_nat_mul]
  unfold ar aq
  rw [one_div,inv_pow,div_eq_mul_inv (2:ℝ)]

private lemma aCard_prod (s : Finset GaussianInt) (f : GaussianInt → ℕ) (h : ∀ p ∈ s, f p ≠ 0) :
    cardFactors (∏ p ∈ s, f p) = ∑ p ∈ s, cardFactors (f p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs : ∀ q ∈ s, f q ≠ 0 := fun q hq => h q (mem_insert_of_mem hq)
    rw [prod_insert hp, sum_insert hp, cardFactors_mul (h _ (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr hs), ih hs]

lemma aVal_count {Y : ℝ} {d : GaussianInt} (hd : IsPrimary d)
    (hs : ∀ p ∈ gPrimeFactors d, (gnorm p : ℝ) ≤ Y) :
    aCount Y (aVal Y d) = (gnorm d).primeFactorsList.length := by
  have h0 := isPrimary_ne_zero hd
  have h1 : aCount Y (aVal Y d) = ∑ p ∈ gPrimeFactors d, aPower p (gVal d p) := by
    rw [aCount,show
      (∑ p : atomP Y, aPower p.1 (aVal Y d p)) = ∑ p ∈ atomP Y, aPower p (gVal d p) from
      sum_coe_sort _ (fun p => aPower p (gVal d p))]
    symm
    refine sum_subset (aP_subset hs) fun p hp hnp => ?_
    rw [gVal_eq_zero_of_not_mem h0 (atomP_mem hp).1 hnp]
    simp [aPower]
  rw [h1,← cardFactors_apply,gnorm_eq_prod_gPrimeFactors h0,aCard_prod]
  · simp only [aPower,cardFactors_pow]
  · intro p hp
    exact pow_ne_zero _ ((gnorm_eq_zero_iff _).not.mpr (mem_gPrimeFactors.mp hp).2.1.2.ne_zero)

end
end AnonFourJointGA

namespace AnonFourJointGA
noncomputable section
open GaussianChen Finset Real
open scoped Classical

theorem atom_main : ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ), 2 ≤ Y → ∀ (S : Finset GaussianInt),
    (∀ d ∈ S, IsPrimary d ∧ ∀ p ∈ gPrimeFactors d, (gnorm p : ℝ) ≤ Y) →
    (∑ d ∈ S, atomW Y d) ≤ C * log Y ∧
    ∀ k : ℕ, (∀ d ∈ S, (gnorm d).primeFactorsList.length = k) →
      (∑ d ∈ S, atomW Y d) ≤ C * log Y / sqrt (1 + log (log Y)) := by
  obtain ⟨B,hB⟩ := atom_sumE
  let C := max (exp (1+B)) (exp (1+B) * (sqrt (π^3/2) / (2*π)))
  refine ⟨C, lt_of_lt_of_le (exp_pos _) (le_max_left _ _), ?_⟩
  intro Y hY S hS
  let n := S.sup (fun d => (atomP Y).sup (gVal d))
  let T := S.image (aVal Y)
  have ht : T ⊆ aBox Y n := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    refine Fintype.mem_piFinset.mpr ?_
    intro p
    have h1 := le_sup (s:=atomP Y) (f:=gVal d) p.2
    have h2 : (atomP Y).sup (gVal d) ≤ n :=
      le_sup (f:=fun d => (atomP Y).sup (gVal d)) hd
    rw [mem_range,aVal]
    omega
  have hs : (∑ d ∈ S, atomW Y d) = ∑ v ∈ T, aWeight Y v := by
    unfold T
    rw [sum_image]
    · exact sum_congr rfl fun d hd => (aVal_weight (hS d hd).1 (hS d hd).2).symm
    · intro d hd d' hd' he
      rw [← aVal_prod (hS d hd).1 (hS d hd).2,he,
          aVal_prod (hS d' hd').1 (hS d' hd').2]
  have hf := atom_fourier (aBox Y n) (aWeight Y) (aCount Y) Y B hY
    (fun t => (aBox_char hY n t).trans (exp_le_exp.mpr (hB Y hY t)))
  have hl : 0 ≤ log Y := by linarith [atomY_log hY]
  have hw (v : atomP Y → ℕ) : 0 ≤ aWeight Y v :=
    prod_nonneg (fun _ _ => aCoef_nonneg _ _ _)
  rw [hs]
  constructor
  · refine (sum_le_sum_of_subset_of_nonneg ht (fun v _ _ => hw v)).trans (hf.1.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hl
  intro k hk
  have ht' : T ⊆ (aBox Y n).filter (fun v => aCount Y v = k) := by
    intro x hx
    refine mem_filter.mpr ⟨ht hx, ?_⟩
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact (aVal_count (hS d hd).1 (hS d hd).2).trans (hk d hd)
  refine (sum_le_sum_of_subset_of_nonneg ht' (fun v _ _ => hw v)).trans ((hf.2 k).trans ?_)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hl)
    (sqrt_nonneg _)
end
end AnonFourJointGA

namespace AnonFourJointGConc
noncomputable section
open GaussianChen Finset Real
open scoped Classical

def om (z : GaussianInt) : ℤ := (gnorm z).primeFactorsList.length
def scale (X : ℕ) (A : ℝ) (k : ℕ) := exp (log (X : ℝ) / (A * k))
def limX (X : ℕ) := exp (log (X : ℝ) / 32)
def sm (Y : ℝ) (d : GaussianInt) : Prop :=
  IsPrimary d ∧ ∀ p ∈ gPrimeFactors d, (gnorm p : ℝ) ≤ Y
def good (X : ℕ) (Y : ℝ) (k : ℕ) (d e : GaussianInt) : Prop :=
  sm Y d ∧ sm Y e ∧ (gnorm d : ℝ) * (gnorm e : ℝ) ≤ limX X ∧
  (k = 1 ∨ log (X : ℝ) ≤ 64 * (log (gnorm d : ℝ) + log (gnorm e : ℝ)))
def plate (X : ℕ) (Y : ℝ) (d e : GaussianInt) :=
  (gBall X).filter fun z => d ∣ z ∧ e ∣ z+1 ∧ ∀ p : GaussianInt,
    IsPrimaryPrime p → (gnorm p : ℝ) ≤ Real.sqrt Y → ¬p ∣ d*e → ¬p ∣ z ∧ ¬p ∣ z+1
def full (X : ℕ) := (gBall X).filter fun z => z ≠ 0 ∧ z ≠ -1

def Pre (X : ℕ) (A : ℝ) (B : ℕ) : Prop :=
  ∀ z ∈ full X, ∃ k : ℕ, 1 ≤ k ∧ 2 ≤ scale X A k ∧
     ∃ d e : GaussianInt, good X (scale X A k) k d e ∧ z ∈ plate X (scale X A k) d e ∧
       |om z - om d| ≤ (B : ℤ) * k ∧ |om (z+1) - om e| ≤ (B : ℤ) * k

def Bound (X : ℕ) (A K : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → 2 ≤ scale X A k → ∀ d e : GaussianInt, good X (scale X A k) k d e →
    ((plate X (scale X A k) d e).card : ℝ) ≤
      K * X * exp (-(k:ℝ)/1024) / (log (scale X A k))^2 *
      AnonFourJointGA.atomW (scale X A k) d * AnonFourJointGA.atomW (scale X A k) e

def Atom (C : ℝ) : Prop :=
  ∀ Y : ℝ, 2 ≤ Y → ∀ S : Finset GaussianInt, (∀ d ∈ S, sm Y d) →
    (∑ d ∈ S, AnonFourJointGA.atomW Y d) ≤ C * log Y ∧
    ∀ k : ℕ, (∀ d ∈ S, (gnorm d).primeFactorsList.length = k) →
      (∑ d ∈ S, AnonFourJointGA.atomW Y d) ≤ C * log Y / sqrt (1 + log (log Y))

def finalBound (X : ℕ) (C : ℝ) : Prop :=
  (∀ a b : ℤ, (((full X).filter (fun z => om z = a ∧ om (z+1) = b)).card : ℝ) ≤
      C * X / log (log X)) ∧
  ∀ m : ℤ, (((full X).filter (fun z => om (z+1) - om z = m)).card : ℝ) ≤
      C * X / sqrt (log (log X))

end
end AnonFourJointGConc

namespace AnonFourJointGConc
noncomputable section
open GaussianChen Finset
open scoped Classical

def cut (X : ℕ) (P : Finset GaussianInt) :=
  P.powerset.filter fun s => (∏ p ∈ s, (gnorm p : ℝ)) ≤ limX X

def W (X : ℕ) (P : Finset GaussianInt) :=
  ∑ s ∈ cut X P, ∏ p ∈ s, 2 / (gnorm p : ℝ)

end
end AnonFourJointGConc

namespace AnonFourJointGConc
noncomputable section
open GaussianChen Finset
open scoped Classical

def cls (X : ℕ) (d a : GaussianInt) : Finset GaussianInt :=
    (gBall X).filter fun z => d ∣ z - a

lemma crt {d p : GaussianInt} (h : IsCoprime d p) (a b : GaussianInt) :
    ∃ c : GaussianInt, ∀ z : GaussianInt, (d ∣ z-a ∧ p ∣ z-b) ↔ d*p ∣ z-c := by
  obtain ⟨u,v,hu⟩ := h
  let c := b * u * d + a * v * p
  have hd : d ∣ c-a := ⟨(b-a)*u, by unfold c; linear_combination a*hu⟩
  have hp : p ∣ c-b := ⟨(a-b)*v, by unfold c; linear_combination b*hu⟩
  refine ⟨c,fun z => ?_⟩
  constructor
  · rintro ⟨ha,hb⟩
    apply IsCoprime.mul_dvd (show IsCoprime d p from ⟨u,v,hu⟩)
    · simpa using dvd_sub ha hd
    · simpa using dvd_sub hb hp
  · intro h
    constructor
    · simpa using dvd_add ((dvd_mul_right d p).trans h) hd
    · simpa using dvd_add ((dvd_mul_left p d).trans h) hp

def rho (p : GaussianInt) := 2 / (gnorm p : ℝ)
def hit (p z : GaussianInt) : ℝ :=
  (if p ∣ z then 1 else 0) + (if p ∣ z+1 then 1 else 0)
def cent (p z : GaussianInt) : ℝ := rho p - hit p z

lemma rho_range {p : GaussianInt} (hp : IsPrimaryPrime p) :
    0 ≤ rho p ∧ rho p ≤ 1 := by
  have h : 2 ≤ (gnorm p : ℝ) := by exact_mod_cast gnorm_prime_ge_two hp.2
  exact ⟨by unfold rho; positivity, (div_le_iff₀ (by linarith : (0:ℝ) < gnorm p)).mpr (by linarith)⟩

lemma hit_sq {p : GaussianInt} (hp : IsPrimaryPrime p) (z : GaussianInt) :
    hit p z ^ 2 = hit p z := by
  by_cases h : p ∣ z
  · have h' : ¬p ∣ z+1 := fun hd =>
      hp.2.not_isUnit (isUnit_of_dvd_one (by simpa using dvd_sub hd h))
    simp [hit,h,h']
  · by_cases h' : p ∣ z+1 <;> simp [hit,h,h']

def alpha (T : Finset GaussianInt) (p : GaussianInt) :=
  if p ∈ T then rho p ^ 2 else rho p
def beta (T : Finset GaussianInt) (p : GaussianInt) :=
  if p ∈ T then 1 - 2*rho p else -1
def loc (T : Finset GaussianInt) (p z : GaussianInt) : ℝ :=
  if p ∈ T then (cent p z)^2 else cent p z
def av (T : Finset GaussianInt) (p : GaussianInt) :=
  alpha T p + beta T p * rho p

lemma loc_eq (T : Finset GaussianInt) {p : GaussianInt} (hp : IsPrimaryPrime p)
    (z : GaussianInt) : loc T p z = alpha T p + beta T p * hit p z := by
  by_cases h : p ∈ T
  · simp only [loc,cent,alpha,beta,h,ite_true]
    linear_combination hit_sq hp z
  · simp only [loc,cent,alpha,beta,h,ite_false]; ring

lemma ab_le (T : Finset GaussianInt) {p : GaussianInt} (hp : IsPrimaryPrime p) :
    |alpha T p| ≤ 1 ∧ |beta T p| ≤ 1 := by
  obtain ⟨h,h'⟩ := rho_range hp
  by_cases hb : p ∈ T <;> simp only [alpha,beta,hb,ite_true,ite_false,abs_le] <;>
    constructor <;> constructor <;> nlinarith

lemma hit_sum {d p : GaussianInt} (h : IsCoprime d p) (X : ℕ) (a : GaussianInt)
    (f : GaussianInt → ℝ) : ∃ b c : GaussianInt,
    ∑ z ∈ cls X d a, hit p z * f z =
    ∑ z ∈ cls X (d*p) b, f z + ∑ z ∈ cls X (d*p) c, f z := by
  obtain ⟨b,hb⟩ := crt h a 0
  obtain ⟨c,hc⟩ := crt h a (-1)
  have h1 : (cls X d a).filter (fun z => p ∣ z) = cls X (d*p) b := by
    ext z; simp [cls, ← hb, and_assoc]
  have h2 : (cls X d a).filter (fun z => p ∣ z+1) = cls X (d*p) c := by
    ext z; simp [cls, ← hc, and_assoc]
  refine ⟨b,c,?_⟩
  rw [← h1,← h2, sum_filter,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun z _ => by simp [hit,add_mul,ite_mul]


lemma ortho (X : ℕ) (T s : Finset GaussianInt) (d a : GaussianInt)
    (hd : d ≠ 0) (hs : ∀ p ∈ s, IsPrimaryPrime p ∧ ¬p ∣ d) :
    |(∑ z ∈ cls X d a, ∏ p ∈ s, loc T p z) -
      Real.pi * X / (gnorm d : ℝ) * ∏ p ∈ s, av T p| ≤
    (10 * Real.sqrt X + 29) * 3^s.card := by
  induction s using Finset.induction_on generalizing d a with
  | empty =>
    simp only [prod_empty, sum_const, nsmul_eq_mul,mul_one,card_empty,pow_zero]
    refine (congruence_disk_card X hd a).trans ?_
    gcongr
    exact div_le_self (by positivity) (by exact_mod_cast (gnorm_pos_iff d).mpr hd)
  | @insert p s hp ih =>
    obtain ⟨hpp,hpd⟩ := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, IsPrimaryPrime q ∧ ¬q ∣ d := fun q hq => hs q (mem_insert_of_mem hq)
    have hs'' : ∀ q ∈ s, IsPrimaryPrime q ∧ ¬q ∣ (d*p) := by
      intro q hq
      obtain ⟨hqp,hqd⟩ := hs' q hq
      refine ⟨hqp,fun h => (hqp.2.dvd_or_dvd h).elim hqd ?_⟩
      exact primaryPrime_not_dvd_of_ne hqp hpp (fun e => hp (e ▸ hq))
    let f := fun z => ∏ q ∈ s, loc T q z
    obtain ⟨b,c,hbc⟩ := hit_sum (hpp.2.coprime_iff_not_dvd.mpr hpd).symm X a f
    have hd' := mul_ne_zero hd hpp.2.ne_zero
    have h1 := ih d a hd hs'
    have h2 := ih (d*p) b hd' hs''
    have h3 := ih (d*p) c hd' hs''
    let A := ∏ q ∈ s, av T q
    let M := Real.pi * X / (gnorm d : ℝ) * A
    let N := Real.pi * X / (gnorm (d*p) : ℝ) * A
    have hav : Real.pi * X / (gnorm d : ℝ) * (av T p * A) =
        alpha T p * M + beta T p * (N+N) := by
      unfold M N av rho
      rw [gnorm_mul, Nat.cast_mul, ← div_div]
      ring
    rw [prod_insert hp, card_insert_of_notMem hp, pow_succ]
    simp only [prod_insert hp,loc_eq T hpp,add_mul,mul_assoc (beta T p),sum_add_distrib,← mul_sum]
    change |alpha T p * (∑ z ∈ cls X d a, f z) + beta T p *
      (∑ z ∈ cls X d a, hit p z * f z) - _| ≤ _
    rw [hbc, hav, add_sub_add_comm, ← mul_sub, ← mul_sub, show ∀ u v : ℝ, u + v - (N + N) = u - N + (v - N) from fun u v => by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    obtain ⟨ha,hb⟩ := ab_le T hpp
    refine (add_le_add (mul_le_mul ha h1 (abs_nonneg _) zero_le_one)
      (mul_le_mul hb ((abs_add_le _ _).trans (add_le_add h2 h3)) (abs_nonneg _) zero_le_one)).trans ?_
    exact le_of_eq (by ring)

end
end AnonFourJointGConc

namespace AnonFourJointGConc
noncomputable section
open GaussianChen Finset Real
open scoped Classical

lemma cut_sub {X : ℕ} {P s : Finset GaussianInt} (h : s ∈ cut X P) : s ⊆ P :=
  mem_powerset.mp (mem_filter.mp h).1

lemma lim_one {X : ℕ} (hx : 1 ≤ X) : 1 ≤ limX X :=
  one_le_exp (div_nonneg (log_nonneg (by exact_mod_cast hx)) (by norm_num))

lemma cut_card {X : ℕ} (hx : 1 ≤ X) {P : Finset GaussianInt}
    (hP : ∀ p ∈ P, IsPrimaryPrime p) : ((cut X P).card : ℝ) ≤ 20 * limX X := by
  let f := fun s : Finset GaussianInt => primary (∏ p ∈ s, p)
  have hs {s : Finset GaussianInt} (h : s ∈ cut X P) : ∀ p ∈ s, IsPrimaryPrime p :=
    fun p hp => hP p (cut_sub h hp)
  have hf {s : Finset GaussianInt} (h : s ∈ cut X P) : gPrimeFactors (f s) = s := by
    rw [show f s = primary (∏ p ∈ s, p) from rfl, gPrimeFactors_primary,
      gPrimeFactors_prod_of_primaryPrimes (hs h)]
  have hn := lim_one hx
  have hc : (cut X P).card ≤ (gPrimaryBall ⌊limX X⌋₊).card := by
    apply card_le_card_of_injOn f
    · intro s h
      refine mem_gPrimaryBall.mpr ⟨isPrimary_primary (gSquarefree_prod_of_primaryPrimes (hs h)).1,?_⟩
      rw [show f s = primary (∏ p ∈ s, p) from rfl, gnorm_primary, gnorm_prod,
        Nat.le_floor_iff (by linarith : 0 ≤ limX X), Nat.cast_prod]
      exact (mem_filter.mp h).2
    · intro s h t g e
      exact (hf h).symm.trans ((congrArg gPrimeFactors e).trans (hf g))
  refine le_trans (Nat.cast_le.mpr hc) ((card_gPrimaryBall_le_twenty ?_).trans ?_)
  · exact Nat.le_floor (by simpa using hn)
  · exact mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num)

lemma W_one {X : ℕ} (hx : 1 ≤ X) (P : Finset GaussianInt) : 1 ≤ W X P := by
  have hh : ∅ ∈ cut X P := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),by rw [prod_empty];exact lim_one hx⟩
  have h := single_le_sum (f := fun s : Finset GaussianInt => ∏ p ∈ s, 2 / (gnorm p : ℝ))
    (fun s _ => by positivity) hh
  rw [prod_empty] at h
  exact h

lemma err_cut {X : ℕ} {P s : Finset GaussianInt} (hP : ∀ p ∈ P, IsPrimaryPrime p)
    (h : s ∈ cut X P) : (3:ℝ)^s.card ≤ (limX X)^2 := by
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (mem_filter.mp h).2 2)
  rw [← prod_pow]
  calc
    _ = ∏ _ ∈ s, (3:ℝ) := by rw [prod_const]
    _ ≤ _ := by
      refine prod_le_prod₀ (fun _ _ => by norm_num) fun p hp => ?_
      have : (2:ℝ) ≤ gnorm p := by exact_mod_cast gnorm_prime_ge_two (hP p (cut_sub h hp)).2
      nlinarith

lemma cent_prod (s t : Finset GaussianInt) (z : GaussianInt) :
    (∏ p ∈ s, cent p z) * (∏ p ∈ t, cent p z) =
    ∏ p ∈ s ∪ t, loc (s ∩ t) p z := by
  rw [← prod_union_inter]
  have h : (s ∪ t).filter (fun p => p ∈ s ∩ t) = s ∩ t := by ext; simp; tauto
  conv_lhs =>
    rhs
    rw [← h, prod_filter]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ s ∩ t <;> simp [hp,loc,sq]

lemma av_prod (s t : Finset GaussianInt) (hs : ∀ p ∈ s, IsPrimaryPrime p) :
    (∏ p ∈ s ∪ t, av (s ∩ t) p) ≤ if s = t then ∏ p ∈ s, rho p else 0 := by
  split
  next h =>
    subst t
    rw [union_idempotent,inter_self]
    have eq (p : GaussianInt) (hp : p ∈ s) : av s p = rho p * (1-rho p) := by
      simp only [av,alpha,beta,hp,ite_true];ring
    refine prod_le_prod₀ ?_ ?_
    · intro p hp
      rw [eq p hp]
      exact mul_nonneg (rho_range (hs p hp)).1 (sub_nonneg.mpr (rho_range (hs p hp)).2)
    · intro p hp
      rw [eq p hp]
      nlinarith [sq_nonneg (rho p)]
  next hn =>
    have h : ∃ p ∈ s ∪ t, p ∉ s ∩ t := by
      by_contra! h
      apply hn
      ext p
      exact ⟨fun hp => (mem_inter.mp (h p (mem_union_left _ hp))).2,
        fun hp => (mem_inter.mp (h p (mem_union_right _ hp))).1⟩
    obtain ⟨p,hp,hn⟩ := h
    exact le_of_eq (prod_eq_zero hp (by simp [av,alpha,beta,hn]))

end
end AnonFourJointGConc

namespace AnonFourJointGConc
noncomputable section
open GaussianChen Finset Real
open scoped Classical

def kern (X : ℕ) (P : Finset GaussianInt) (z : GaussianInt) :=
  ∑ s ∈ cut X P, ∏ p ∈ s, cent p z

lemma kern_eq {X : ℕ} {P : Finset GaussianInt} {z : GaussianInt}
    (hz : ∀ p ∈ P, ¬p ∣ z ∧ ¬p ∣ z+1) : kern X P z = W X P := by
  refine sum_congr rfl fun s hs => prod_congr rfl fun p hp => ?_
  obtain ⟨h1,h2⟩ := hz p (cut_sub hs hp)
  simp [cent,rho,hit,h1,h2]

lemma pair_le {X : ℕ} {P : Finset GaussianInt} {d a : GaussianInt}
    (hd : d ≠ 0) (hP : ∀ p ∈ P, IsPrimaryPrime p ∧ ¬p ∣ d)
    (s : Finset GaussianInt) (hs : s ∈ cut X P) (t : Finset GaussianInt)
    (ht : t ∈ cut X P) :
    (∑ z ∈ cls X d a, (∏ p ∈ s, cent p z) * (∏ p ∈ t, cent p z)) ≤
    Real.pi * X / (gnorm d : ℝ) * (if s = t then ∏ p ∈ s, rho p else 0) +
      (10 * Real.sqrt X + 29) * (limX X)^4 := by
  have h := ortho X (s ∩ t) (s ∪ t) d a hd
    (fun p hp => hP p (union_subset (cut_sub hs) (cut_sub ht) hp))
  simp_rw [cent_prod]
  refine le_trans (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h))
    (add_le_add (mul_le_mul_of_nonneg_left (av_prod s t
      (fun p hp => (hP p (cut_sub hs hp)).1)) (by positivity))
      (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have hh (p : GaussianInt) (hp : p ∈ P) := (hP p hp).1
  calc
    _ ≤ (3:ℝ)^(s.card+t.card) := pow_le_pow_right₀ (by norm_num) (card_union_le _ _)
    _ = 3^s.card * 3^t.card := pow_add _ _ _
    _ ≤ (limX X)^2 * (limX X)^2 := mul_le_mul (err_cut hh hs) (err_cut hh ht)
      (by positivity) (by positivity)
    _ = _ := by ring

lemma kern_upper {X : ℕ} (hx : 1 ≤ X) {P : Finset GaussianInt} {d a : GaussianInt}
    (hd : d ≠ 0) (hP : ∀ p ∈ P, IsPrimaryPrime p ∧ ¬p ∣ d) :
    (∑ z ∈ cls X d a, (kern X P z)^2) ≤
    Real.pi * X / (gnorm d : ℝ) * W X P +
      400 * (10 * Real.sqrt X + 29) * (limX X)^6 := by
  let S := cut X P
  let F (s : Finset GaussianInt) (z : GaussianInt) := ∏ p ∈ s, cent p z
  have he : (∑ z ∈ cls X d a, (kern X P z)^2) =
      ∑ s ∈ S, ∑ t ∈ S, ∑ z ∈ cls X d a, F s z * F t z := by
    simp only [kern,sq,sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he]
  refine le_trans (sum_le_sum fun s hs => sum_le_sum fun t ht =>
    pair_le (a := a) hd hP s hs t ht) ?_
  let M := Real.pi * X / (gnorm d : ℝ)
  let E := (10 * Real.sqrt X + 29) * (limX X)^4
  have eq (s : Finset GaussianInt) (hs : s ∈ S) :
      (∑ t ∈ S, (M * (if s = t then ∏ p ∈ s, rho p else 0) + E)) =
      M * (∏ p ∈ s, rho p) + S.card * E := by
    rw [sum_add_distrib, ← mul_sum, sum_ite_eq, ite_eq_left hs, sum_const, nsmul_eq_mul]
  change (∑ s ∈ S, ∑ t ∈ S, (M * (if s = t then ∏ p ∈ s, rho p else 0) + E)) ≤ _
  rw [sum_congr rfl eq, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  refine add_le_add (le_refl _) ?_
  have hc : (S.card : ℝ) ≤ 20 * limX X := cut_card hx (fun p hp => (hP p hp).1)
  have hh : 0 < limX X := exp_pos _
  calc
    (S.card : ℝ) * (S.card * E) ≤ (20 * limX X) * (20 * limX X * E) := by
      have : 0 ≤ E := by unfold E; positivity
      gcongr
    _ = _ := by unfold E;ring

end
end AnonFourJointGConc

namespace AnonFourJointGConc
noncomputable section
open GaussianChen Finset Real
open scoped Classical

lemma lim_seven {X : ℕ} (hx : 1 ≤ X) : (limX X)^7 ≤ sqrt (X : ℝ) := by
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0:ℝ) < X := by linarith
  rw [limX,← Real.exp_nat_mul,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx0]
  exact Real.exp_le_exp.mpr (by norm_num; linarith [log_nonneg hx'])

lemma err_bound {X : ℕ} (hx : 1 ≤ X) {D : ℝ} (hd : 0 < D) (hb : D ≤ limX X) :
    400 * (10 * sqrt X + 29) * (limX X)^6 ≤ 15600 * X / D := by
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have h1 : 1 ≤ sqrt (X:ℝ) := Real.one_le_sqrt.mpr hx'
  have hh : 0 < limX X := exp_pos _
  apply (le_div_iff₀ hd).mpr
  calc
    _ ≤ 400 * (39 * sqrt X) * (limX X)^6 * limX X := by gcongr; linarith
    _ = 15600 * sqrt X * (limX X)^7 := by ring
    _ ≤ 15600 * sqrt X * sqrt X := mul_le_mul_of_nonneg_left (lim_seven hx) (by positivity)
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt (by positivity)]

lemma sifted {X : ℕ} (hx : 1 ≤ X) {P : Finset GaussianInt} {d a : GaussianInt}
    (hd : d ≠ 0) (hb : (gnorm d : ℝ) ≤ limX X)
    (hP : ∀ p ∈ P, IsPrimaryPrime p ∧ ¬p ∣ d) (S : Finset GaussianInt)
    (hs : S ⊆ cls X d a) (hz : ∀ z ∈ S, ∀ p ∈ P, ¬p ∣ z ∧ ¬p ∣ z+1) :
    (S.card : ℝ) * W X P ≤ (Real.pi + 15600) * X / (gnorm d : ℝ) := by
  have hl : (S.card : ℝ) * (W X P)^2 ≤ ∑ z ∈ cls X d a, (kern X P z)^2 := by
    refine le_trans (b := ∑ z ∈ S, (kern X P z)^2) ?_
      (sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => sq_nonneg _))
    rw [sum_congr rfl (fun z hm => congrArg (fun x : ℝ => x^2) (kern_eq (hz z hm)))]
    simp
  have hU := kern_upper (a := a) hx hd hP
  have hW := W_one hx P
  have hp : (0:ℝ) < gnorm d := by exact_mod_cast (gnorm_pos_iff d).mpr hd
  have hE := (err_bound hx hp hb).trans
    (le_mul_of_one_le_right (by positivity) hW)
  apply le_of_mul_le_mul_right _ (show 0 < W X P by linarith)
  rw [mul_assoc,← sq]
  refine hl.trans (hU.trans ((add_le_add (le_refl _) hE).trans ?_))
  exact le_of_eq (by ring)

theorem raw_main : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 4 ≤ X → ∀ Y : ℝ, 2 ≤ Y →
    ∀ (k : ℕ) (d e : GaussianInt), good X Y k d e →
      ((plate X Y d e).card : ℝ) *
        W X ((AnonFourJointGA.atomP (Real.sqrt Y)).filter (fun p => ¬p ∣ d*e)) ≤
          C * X / ((gnorm d : ℝ) * (gnorm e : ℝ)) := by
  refine ⟨Real.pi + 15600,by positivity,?_⟩
  intro X hx Y _ k d e h
  let P := (AnonFourJointGA.atomP (Real.sqrt Y)).filter (fun p => ¬p ∣ d*e)
  have hd := isPrimary_ne_zero h.1.1
  have he := isPrimary_ne_zero h.2.1.1
  have hde := mul_ne_zero hd he
  have hb : (gnorm (d*e) : ℝ) ≤ limX X := by
    rw [gnorm_mul,Nat.cast_mul];exact h.2.2.1
  rcases (plate X Y d e).eq_empty_or_nonempty with hem|⟨z,hz⟩
  · rw [hem,card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨_,h1,h2,_⟩ := mem_filter.mp hz
  obtain ⟨u,hu⟩ := h1
  obtain ⟨v,hv⟩ := h2
  have hc : IsCoprime d e :=
    ⟨-u,v,by linear_combination hu - hv⟩
  obtain ⟨a,ha⟩ := crt hc 0 (-1)
  have hP : ∀ p ∈ P, IsPrimaryPrime p ∧ ¬p ∣ d*e := by
    intro p hp
    exact ⟨(AnonFourJointGA.atomP_mem (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  have hs : plate X Y d e ⊆ cls X (d*e) a := by
    intro w hw
    obtain ⟨hg,hw1,hw2,_⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hg,(ha w).mp (by simpa using And.intro hw1 hw2)⟩
  have hz' : ∀ w ∈ plate X Y d e, ∀ p ∈ P, ¬p ∣ w ∧ ¬p ∣ w+1 := by
    intro w hw p hp
    exact (mem_filter.mp hw).2.2.2 p (hP p hp).1
      (AnonFourJointGA.atomP_mem (mem_filter.mp hp).1).2 (hP p hp).2
  have hh := sifted (by omega : 1 ≤ X) hde hb hP _ hs hz'
  rw [gnorm_mul,Nat.cast_mul] at hh
  exact hh

end
end AnonFourJointGConc

namespace AnonFourJointGConc
noncomputable section
open GaussianChen Finset Real
open scoped Classical

private lemma sp_quadratic (x : ℝ) (hx : 0 ≤ x) :
    2*x ≤ log (1+2*x) + 4*x^2 := by
  have hp : 0 < 1+2*x := by positivity
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have h1 : 2*x - 4*x^2 ≤ 1 - (1+2*x)⁻¹ := by
    rw [le_sub_comm,← one_div,div_le_iff₀ hp]
    nlinarith only [pow_nonneg hx 3]
  linarith

theorem product_low : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y →
    (log Y)^2 ≤ C * ∏ p ∈ AnonFourJointGA.atomP (sqrt Y), (1 + 2 / (gnorm p : ℝ)) := by
  obtain ⟨C,hC,h⟩ := gMertens_sum_inv_error
  let D := 2 * (log 2 + log (log 2) + C / log 2) + 160
  refine ⟨exp D,exp_pos _, ?_⟩
  intro Y hY
  have hYp : 0 < Y := by linarith
  have hy : 1 < sqrt Y := by
    exact (lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr (by linarith)
  let z := ⌊sqrt Y⌋₊ + 1
  have hz : 2 ≤ z := Nat.succ_le_succ (Nat.le_floor (by simpa using hy.le))
  have hz' : sqrt Y < z := by simpa [z] using Nat.lt_floor_add_one (sqrt Y)
  have hl := log_pos hy
  have hz1 := log_le_log (by linarith) hz'.le
  have hll := log_le_log hl hz1
  have hM := h 2 z (by decide) hz
  rw [log_div (hl.trans_le hz1).ne' (by positivity)] at hM
  norm_num only [Nat.cast_ofNat] at hM
  have hsq := sum_gPrimeAnnulus_inv_sq_le 2 z (by decide) hz
  norm_num at hsq
  let f := fun p : GaussianInt => 1 + 2 / (gnorm p : ℝ)
  have hb : 2 * (∑ p ∈ gPrimeAnnulus 2 z, 1 / (gnorm p:ℝ)) ≤
      (∑ p ∈ gPrimeAnnulus 2 z, log (f p)) + 4 *
        (∑ p ∈ gPrimeAnnulus 2 z, ((gnorm p:ℝ)^2)⁻¹) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    simpa only [f,one_div,div_eq_mul_inv,one_mul,inv_pow] using
      sp_quadratic (1 / (gnorm p : ℝ)) (by positivity)
  have hfp (p : GaussianInt) : 0 < f p := by unfold f; positivity
  have hp : AnonFourJointGA.atomP (sqrt Y) = gPrimeAnnulus 2 z := by
    simp only [AnonFourJointGA.atomP,gPrimeAnnulus,z,Nat.add_sub_cancel]
    exact (filter_true_of_mem (fun p hp => gnorm_prime_ge_two (mem_gPrimaryPrimes.mp hp).1.2)).symm
  have he : log (log Y) = log 2 + log (log (sqrt Y)) := by
    rw [← log_mul (by norm_num) hl.ne', log_sqrt hYp.le, mul_div_cancel₀ _ (by norm_num)]
  have hlogY : 0 < log Y := log_pos (by linarith)
  rw [hp]
  change (log Y)^2 ≤ exp D * (∏ p ∈ gPrimeAnnulus 2 z, f p)
  have hpos := prod_pos (s := gPrimeAnnulus 2 z) (fun p _ => hfp p)
  rw [← log_le_log_iff (by positivity) (mul_pos (exp_pos _) hpos),log_mul (exp_pos _).ne' hpos.ne',
      log_pow,log_exp,log_prod (fun p _ => (hfp p).ne')]
  push_cast
  unfold D
  linarith only [hb,hsq,he,hll,(abs_le.mp hM).1]

end
end AnonFourJointGConc

namespace AnonFourJointGConc
noncomputable section
open GaussianChen Finset Real
open scoped Classical

private lemma rank_moment {α : Type} [DecidableEq α] (P : Finset α) (r w : α → ℝ)
    (hr : ∀ p ∈ P, 0 ≤ r p) (hw : ∀ p ∈ P, 0 ≤ w p) :
    (∑ s ∈ P.powerset, (∏ p ∈ s, r p) * ∑ p ∈ s, w p) ≤
      (∏ p ∈ P, (1 + r p)) * ∑ p ∈ P, r p * w p := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hp1 := hr p (mem_insert_self _ _)
    have wp1 := hw p (mem_insert_self _ _)
    have hr' : ∀ q ∈ P, 0 ≤ r q := fun q hq => hr q (mem_insert_of_mem hq)
    have hw' : ∀ q ∈ P, 0 ≤ w q := fun q hq => hw q (mem_insert_of_mem hq)
    specialize ih hr' hw'
    rw [sum_powerset_insert hp,prod_insert hp,sum_insert hp]
    have he :
        (∑ s ∈ P.powerset, (∏ q ∈ insert p s, r q) * ∑ q ∈ insert p s, w q) =
        r p * w p * (∏ q ∈ P, (1+r q)) +
          r p * ∑ s ∈ P.powerset, (∏ q ∈ s, r q) * ∑ q ∈ s, w q := by
      rw [prod_one_add, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun s hs => ?_
      have hps : p ∉ s := fun h => hp (mem_powerset.mp hs h)
      rw [prod_insert hps, sum_insert hps]
      ring
    rw [he]
    have h0 : 0 ≤ ∏ q ∈ P, (1+r q) :=
      prod_nonneg fun q hq => add_nonneg zero_le_one (hr' q hq)
    linarith only [ih, mul_le_mul_of_nonneg_left ih hp1,
      mul_nonneg (mul_nonneg (sq_nonneg (r p)) wp1) h0]

private lemma rank_markov (X : ℕ) (hX : 4 ≤ X) (P : Finset GaussianInt)
    (hP : ∀ p ∈ P, 2 ≤ (gnorm p : ℝ))
    (hsmall : ∑ p ∈ P, (2 / (gnorm p : ℝ)) * log (gnorm p : ℝ) ≤ log X / 64) :
    (∏ p ∈ P, (1 + 2 / (gnorm p : ℝ))) ≤ 2 * W X P := by
  let r := fun p : GaussianInt => 2 / (gnorm p : ℝ)
  let w := fun p : GaussianInt => log (gnorm p : ℝ)
  have hr (p : GaussianInt) : 0 ≤ r p := by unfold r; positivity
  have hw (p : GaussianInt) (hp : p ∈ P) : 0 ≤ w p :=
    log_nonneg (le_trans (by norm_num) (hP _ hp))
  have hl : 0 < log X := log_pos (by exact_mod_cast (show 1 < X by omega))
  have hp : 0 ≤ ∏ p ∈ P, (1 + r p) := prod_nonneg fun p _ => add_nonneg zero_le_one (hr p)
  have hm := (rank_moment P r w (fun p _ => hr p) hw).trans
    (mul_le_mul_of_nonneg_left hsmall hp)
  have hd :
      (∏ p ∈ P, (1 + r p)) * (log X / 32) ≤
        W X P * (log X / 32) + (∑ s ∈ P.powerset, (∏ p ∈ s, r p) * ∑ p ∈ s, w p) := by
    unfold W cut
    rw [prod_one_add,sum_filter,sum_mul,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    have hsP := mem_powerset.mp hs
    have hp0 := prod_nonneg (s:=s) (fun p _ => hr p)
    split
    · exact le_add_of_nonneg_right (mul_nonneg hp0 (sum_nonneg (fun p hp => hw p (hsP hp))))
    · rename_i hbig
      rw [zero_mul,zero_add]
      apply mul_le_mul_of_nonneg_left _ hp0
      unfold limX at hbig
      have hh := log_le_log (exp_pos _) (le_of_not_ge hbig)
      rw [log_exp,log_prod (fun p hp => ne_of_gt (lt_of_lt_of_le (by norm_num)
        (hP p (hsP hp))))] at hh
      exact hh
  change (∏ p ∈ P, (1 + r p)) ≤ _
  apply le_of_mul_le_mul_right _ hl
  change (∑ s ∈ P.powerset, (∏ p ∈ s, r p) * ∑ p ∈ s, w p) ≤
    (∏ p ∈ P, (1+r p)) * (log X / 64) at hm
  linarith only [hd,hm]

theorem rank_main : ∃ A : ℝ, 64 ≤ A ∧ ∀ X : ℕ, 4 ≤ X → ∀ k : ℕ, 1 ≤ k →
    2 ≤ scale X A k → ∀ P : Finset GaussianInt, P ⊆ AnonFourJointGA.atomP (scale X A k) →
    (∏ p ∈ P, (1 + 2 / (gnorm p : ℝ))) ≤ 2 * W X P := by
  obtain ⟨C,hC,h⟩ := AnonFourJointGA.atom_log
  let A := 64 + 128*C
  have hA : 64 ≤ A := by unfold A; linarith
  refine ⟨A,hA,?_⟩
  intro X hX k hk hY P hP
  have hm {q : GaussianInt} (hq : q ∈ AnonFourJointGA.atomP (scale X A k)) :
      2 ≤ (gnorm q : ℝ) := by exact_mod_cast gnorm_prime_ge_two (AnonFourJointGA.atomP_mem hq).1.2
  refine rank_markov X hX P (fun p hp => hm (hP hp)) ?_
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 < log X := log_pos (by exact_mod_cast (show 1 < X by omega))
  have ha : 0 < A := by linarith
  have hak : 128*C ≤ A*k := by
    have hh := le_mul_of_one_le_right ha.le hk'
    exact le_trans (by unfold A; linarith) hh
  calc
    _ = 2 * ∑ p ∈ P, log (gnorm p : ℝ) / (gnorm p : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl (fun p _ => ?_)
      ring
    _ ≤ 2 * ∑ p ∈ AnonFourJointGA.atomP (scale X A k), log (gnorm p : ℝ) / (gnorm p : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum_of_subset_of_nonneg hP fun p hp _ => ?_
      exact div_nonneg (log_nonneg (le_trans (by norm_num) (hm hp))) (by positivity)
    _ ≤ 2 * (C * log (scale X A k)) := mul_le_mul_of_nonneg_left (h _ hY) (by norm_num)
    _ ≤ _ := by
      rw [scale,log_exp,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hak hl.le]

end
end AnonFourJointGConc

namespace AnonFourJointGConc
noncomputable section
open GaussianChen Finset Real
open scoped Classical

private def eFactor (p : GaussianInt) : ℝ := 1 + 2 / (gnorm p : ℝ)

private lemma eFactor_ge (p : GaussianInt) : 1 ≤ eFactor p :=
  le_add_of_nonneg_right (by positivity)

private lemma eprod_ge (S : Finset GaussianInt) : 0 ≤ ∏ p ∈ S, eFactor p :=
  zero_le_one.trans (one_le_prod₀ fun p _ => eFactor_ge p)

private lemma recover_factors (Y : ℝ) {d e : GaussianInt} (hd : d ≠ 0) (he : e ≠ 0) :
    ∏ p ∈ AnonFourJointGA.atomP (sqrt Y), eFactor p ≤
      (∏ p ∈ (AnonFourJointGA.atomP (sqrt Y)).filter (fun p => ¬p ∣ d*e), eFactor p) *
      ((∏ p ∈ gPrimeFactors d, eFactor p) * ∏ p ∈ gPrimeFactors e, eFactor p) := by
  let S := AnonFourJointGA.atomP (sqrt Y)
  let T := S.filter (fun p => ¬ ¬ p ∣ d*e)
  have ht : T ⊆ gPrimeFactors d ∪ gPrimeFactors e := by
    rw [← gPrimeFactors_mul hd he]
    intro p hp
    obtain ⟨hm, hn⟩ := mem_filter.mp hp
    exact mem_gPrimeFactors.mpr ⟨mul_ne_zero hd he, (AnonFourJointGA.atomP_mem hm).1, not_not.mp hn⟩
  rw [← prod_filter_mul_prod_filter_not S (fun p => ¬p ∣ d*e) eFactor]
  refine mul_le_mul_of_nonneg_left ?_ (eprod_ge _)
  refine (prod_le_prod_of_subset_of_one_le₀ (f:=eFactor) ht
    (fun p _ => zero_le_one.trans (eFactor_ge p)) (fun p _ _ => eFactor_ge p)).trans ?_
  rw [← prod_union_inter]
  exact le_mul_of_one_le_right (eprod_ge _) (one_le_prod₀ fun p _ => eFactor_ge p)

private lemma tilt {X k : ℕ} {A Y : ℝ} {d e : GaussianInt} (ha : 64 ≤ A)
    (hk : 1 ≤ k) (hY : 2 ≤ Y) (hscale : Y = scale X A k)
    (hg : good X Y k d e) :
    1 ≤ exp 1 * exp (-(k:ℝ)/1024) *
      exp (log (gnorm d : ℝ) / (16 * log Y)) * exp (log (gnorm e : ℝ) / (16 * log Y)) := by
  have hlog := log_pos (show 1 < Y by linarith)
  rw [← exp_add, ← exp_add, ← exp_add, one_le_exp_iff, add_assoc, ← add_div]
  rcases hg.2.2.2 with hk1 | hL
  · have hd : (1:ℝ) ≤ gnorm d := by
      exact_mod_cast (gnorm_pos_iff d).mpr (isPrimary_ne_zero hg.1.1)
    have he : (1:ℝ) ≤ gnorm e := by
      exact_mod_cast (gnorm_pos_iff e).mpr (isPrimary_ne_zero hg.2.1.1)
    rw [hk1, Nat.cast_one]
    exact add_nonneg (by norm_num) (div_nonneg (add_nonneg (log_nonneg hd) (log_nonneg he))
      (by positivity))
  · have ha0 : 0 < A := by linarith
    have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
    have hident : log (X:ℝ) = A*k*log Y := by
      rw [hscale, scale, log_exp, mul_div_cancel₀ _ (by positivity)]
    have hle : (k:ℝ) / 1024 ≤
        (log (gnorm d:ℝ) + log (gnorm e:ℝ)) / (16 * log Y) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hL,hident,mul_le_mul_of_nonneg_right
        (show 1 ≤ A by linarith) (mul_pos hk0 hlog).le]
    linarith

theorem bound_main
    (raw : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 4 ≤ X → ∀ Y : ℝ, 2 ≤ Y →
      ∀ (k : ℕ) (d e : GaussianInt), good X Y k d e →
        ((plate X Y d e).card : ℝ) *
          W X ((AnonFourJointGA.atomP (Real.sqrt Y)).filter (fun p => ¬p ∣ d*e)) ≤
            C * X / ((gnorm d : ℝ) * (gnorm e : ℝ))) :
    ∃ A K : ℝ, 64 ≤ A ∧ 0 < K ∧ ∀ X : ℕ, 4 ≤ X → Bound X A K := by
  obtain ⟨A,hA,hW⟩ := rank_main
  obtain ⟨C,hC,hraw⟩ := raw
  obtain ⟨D,hD,hprod⟩ := product_low
  refine ⟨A, 2*C*D*exp 1, hA, by positivity, ?_⟩
  intro X hX k hk hY d e hg
  let Y := scale X A k
  let P := (AnonFourJointGA.atomP (sqrt Y)).filter (fun p => ¬p ∣ d*e)
  let E := (∏ p ∈ gPrimeFactors d, eFactor p) * ∏ p ∈ gPrimeFactors e, eFactor p
  have hE : 0 ≤ E := mul_nonneg (eprod_ge _) (eprod_ge _)
  have hd := isPrimary_ne_zero hg.1.1
  have he := isPrimary_ne_zero hg.2.1.1
  have hd' : 0 < (gnorm d:ℝ) := by exact_mod_cast (gnorm_pos_iff d).mpr hd
  have he' : 0 < (gnorm e:ℝ) := by exact_mod_cast (gnorm_pos_iff e).mpr he
  have hl : 0 < log Y := log_pos (by change 2 ≤ Y at hY; linarith)
  have hP : P ⊆ AnonFourJointGA.atomP Y := by
    intro p hp
    obtain ⟨hp',_⟩ := mem_filter.mp hp
    obtain ⟨hpr,hpn⟩ := AnonFourJointGA.atomP_mem hp'
    exact mem_gPrimaryPrimes.mpr ⟨hpr, Nat.le_floor
      (hpn.trans (sqrt_le_self_iff.mpr (Or.inr (by change 2 ≤ Y at hY; linarith))))⟩
  have hs : (log Y)^2 ≤ D * (2 * W X P * E) :=
    (hprod Y hY).trans (mul_le_mul_of_nonneg_left ((recover_factors Y hd he).trans
      (mul_le_mul_of_nonneg_right (hW X hX k hk hY P hP) hE)) hD.le)
  have ht := tilt hA hk hY rfl hg
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  calc
    _ ≤ ((plate X Y d e).card : ℝ) * (D * (2 * W X P * E)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (((plate X Y d e).card:ℝ) * W X P) * (2 * D * E) := by ring
    _ ≤ C * X / ((gnorm d:ℝ) * gnorm e) * (2 * D * E) :=
      mul_le_mul_of_nonneg_right (hraw X hX Y hY k d e hg) (by positivity)
    _ ≤ C * X / ((gnorm d:ℝ) * gnorm e) * (2 * D * E) *
        (exp 1 * exp (-(k:ℝ)/1024) * exp (log (gnorm d : ℝ) / (16 * log Y)) *
          exp (log (gnorm e : ℝ) / (16 * log Y))) :=
      le_mul_of_one_le_right (by positivity) ht
    _ = _ := by
      dsimp only [E,eFactor,AnonFourJointGA.atomW,Y] at *
      field_simp

end
end AnonFourJointGConc

namespace AnonFourJointGConc
noncomputable section
open GaussianChen Finset Real
open ArithmeticFunction (cardFactors cardFactors_pow cardFactors_one cardFactors_mul
  cardFactors_apply cardFactors_apply_prime)
open scoped Classical

private lemma scale_bracket {X : ℕ} {A q : ℝ} (hA : 64 ≤ A) (hq : 2 ≤ q)
    (h : q ≤ scale X A 1) :
    ∃ k : ℕ, 1 ≤ k ∧ q ≤ scale X A k ∧ sqrt (scale X A k) < q := by
  have ha : 0 < A := by linarith
  have hq0 : 0 < q := by linarith
  have hl := log_pos (show 1 < q by linarith)
  have hlog := log_le_log hq0 h
  rw [scale, log_exp, Nat.cast_one, mul_one] at hlog
  let t := log X / (A * log q)
  have ht : 1 ≤ t := by
    rw [show t = log X / (A * log q) from rfl, le_div_iff₀ (by positivity)]
    linarith [(le_div_iff₀ ha).mp hlog]
  let k := ⌊t⌋₊
  have hk : 1 ≤ k := Nat.le_floor (by simpa using ht)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  refine ⟨k, hk, ?_, ?_⟩
  · have hf : (k : ℝ) ≤ log X / (A * log q) := Nat.floor_le (by linarith : 0 ≤ t)
    rw [← exp_log hq0, scale, exp_le_exp, le_div_iff₀ (by positivity)]
    linarith [(le_div_iff₀ (show 0 < A * log q by positivity)).mp hf]
  · have hf : log X / (A * log q) < 2 * (k : ℝ) :=
      (Nat.lt_floor_add_one t).trans_le (by change (k:ℝ) + 1 ≤ _; linarith)
    rw [sqrt_lt' hq0, scale, ← exp_log hq0, ← exp_nat_mul, exp_lt_exp]
    push_cast
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (show 0 < A * log q by positivity)).mp hf]

private lemma scale_margin {X : ℕ} {A m q : ℝ} (hA : 64 ≤ A) (hm : 0 < m)
    (hq : 2 ≤ q) (hs : q ≤ scale X A 1) (hL : limX X < m*q) :
    log X ≤ 64 * log m := by
  have ha : 0 < A := by linarith
  have hq0 : 0 < q := by linarith
  have hl := log_pos (show 1 < q by linarith)
  have hlog := log_le_log hq0 hs
  rw [scale, log_exp, Nat.cast_one, mul_one, le_div_iff₀ ha] at hlog
  have hgt := log_lt_log (show 0 < limX X by unfold limX; positivity) hL
  rw [limX, log_exp, log_mul hm.ne' hq0.ne'] at hgt
  nlinarith [mul_nonneg (sub_nonneg.mpr hA) hl.le]

private lemma take_small {X : ℕ} {A : ℝ} (hA : 64 ≤ A) (hY : 2 ≤ scale X A 1)
    (m r : GaussianInt) (hm : m ≠ 0) (hr : r ≠ 0)
    (hL : (gnorm m : ℝ) ≤ limX X)
    (hS : ∀ p ∈ gPrimeFactors m, (gnorm p : ℝ) ≤ scale X A 1 ∧
      ∀ q ∈ gPrimeFactors r, gnorm p ≤ gnorm q) :
    ∃ (m' r' : GaussianInt) (k : ℕ), m*r = m'*r' ∧ 1 ≤ k ∧ 2 ≤ scale X A k ∧
      (gnorm m' : ℝ) ≤ limX X ∧ (k = 1 ∨ log X ≤ 64 * log (gnorm m' : ℝ)) ∧
      (∀ p ∈ gPrimeFactors m', (gnorm p : ℝ) ≤ scale X A k) ∧
      (∀ p ∈ gPrimeFactors r', sqrt (scale X A k) < (gnorm p : ℝ)) := by
  induction hn : gnorm r using Nat.strong_induction_on generalizing m r with
  | ind n ih =>
    by_cases hstop : ∀ p ∈ gPrimeFactors r, scale X A 1 < (gnorm p : ℝ)
    · refine ⟨m, r, 1, rfl, le_rfl, hY, hL, Or.inl rfl, fun p hp => (hS p hp).1, ?_⟩
      exact fun p hp => (sqrt_le_self_iff.mpr (Or.inr (by linarith : 1 ≤ scale X A 1))).trans_lt (hstop p hp)
    push Not at hstop
    obtain ⟨q, hq, hqY⟩ := hstop
    obtain ⟨p, hp, hmin⟩ := (gPrimeFactors r).exists_min_image gnorm ⟨q,hq⟩
    obtain ⟨_,hpp,t,ht⟩ := mem_gPrimeFactors.mp hp
    have ht0 : t ≠ 0 := right_ne_zero_of_mul (ht ▸ hr : p*t ≠ 0)
    have hp2 := gnorm_prime_ge_two hpp.2
    have hp2' : (2:ℝ) ≤ gnorm p := by exact_mod_cast hp2
    have hpY : (gnorm p : ℝ) ≤ scale X A 1 := (Nat.cast_le.mpr (hmin q hq)).trans hqY
    by_cases hmL : (gnorm m : ℝ) * (gnorm p : ℝ) ≤ limX X
    · have htn : gnorm t < n := by
        rw [← hn, ht, gnorm_mul]
        exact lt_mul_of_one_lt_left ((gnorm_pos_iff t).mpr ht0) hp2
      have hSt : ∀ x ∈ gPrimeFactors (m*p), (gnorm x : ℝ) ≤ scale X A 1 ∧
          ∀ y ∈ gPrimeFactors t, gnorm x ≤ gnorm y := by
        intro x hx
        have hxt : ∀ y ∈ gPrimeFactors t, gnorm p ≤ gnorm y := by
          intro y hy
          apply hmin
          rw [ht, gPrimeFactors_mul hpp.2.ne_zero ht0]
          exact mem_union_right _ hy
        rw [gPrimeFactors_mul hm hpp.2.ne_zero, gPrimeFactors_prime hpp, mem_union,
          mem_singleton] at hx
        rcases hx with hx | rfl
        · exact ⟨(hS x hx).1, fun y hy => ((hS x hx).2 p hp).trans (hxt y hy)⟩
        · exact ⟨hpY, hxt⟩
      rw [ht, ← mul_assoc]
      exact ih _ htn (m*p) t (mul_ne_zero hm hpp.2.ne_zero) ht0
        (by rw [gnorm_mul, Nat.cast_mul]; exact hmL) hSt rfl
    · obtain ⟨k, hk, hpk, hkp⟩ := scale_bracket hA hp2' hpY
      refine ⟨m,r,k,rfl,hk,hp2'.trans hpk,hL,Or.inr ?_,?_,?_⟩
      · exact scale_margin hA (by exact_mod_cast (gnorm_pos_iff m).mpr hm) hp2' hpY
          (lt_of_not_ge hmL)
      · exact fun x hx => (Nat.cast_le.mpr ((hS x hx).2 p hp)).trans hpk
      · exact fun x hx => hkp.trans_le (Nat.cast_le.mpr (hmin x hx))

private lemma om_prime_le {p : GaussianInt} (hp : IsPrimaryPrime p) :
    cardFactors (gnorm p) ≤ 2 := by
  rcases primaryPrime_dichotomy hp with rfl | h | ⟨q,hq,_,rfl⟩
  · rw [gnorm_gOnePlusI, cardFactors_apply_prime Nat.prime_two]
    decide
  · rw [cardFactors_apply_prime h.1]
    decide
  · rw [gnorm_natCast, cardFactors_pow, cardFactors_apply_prime hq, mul_one]

private lemma rough_weight {Y : ℝ} (hY : 2 ≤ Y) {z : GaussianInt} (hz : z ≠ 0)
    (hs : ∀ p ∈ gPrimeFactors z, sqrt Y < (gnorm p : ℝ)) :
    (cardFactors (gnorm z) : ℝ) * log Y ≤ 4 * log (gnorm z : ℝ) := by
  induction hn : gnorm z using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    rw [← hn]
    by_cases hu : IsUnit z
    · simp [gnorm_unit hu]
    obtain ⟨p,hp,hd⟩ := exists_prime_and_dvd_of_not_isUnit hz hu
    have hpp := isPrimaryPrime_primary hp
    have hmem : primary p ∈ gPrimeFactors z :=
      mem_gPrimeFactors.mpr ⟨hz,hpp,(primary_associated p).dvd.trans hd⟩
    have hf := hs _ hmem
    have hp2 := om_prime_le hpp
    rw [gnorm_primary] at hf hp2
    have hp0 : 0 < gnorm p := (gnorm_pos_iff p).mpr hp.ne_zero
    have hp0' : 0 < (gnorm p : ℝ) := by exact_mod_cast hp0
    have hy0 : 0 < Y := by linarith
    have hlog := log_lt_log hy0 ((sqrt_lt' hp0').mp hf)
    rw [log_pow] at hlog
    push_cast at hlog
    have hb := mul_le_mul_of_nonneg_right (show (cardFactors (gnorm p) : ℝ) ≤ 2 by exact_mod_cast hp2)
      (log_nonneg (by linarith : 1 ≤ Y))
    obtain ⟨t,ht⟩ := hd
    have ht0 : t ≠ 0 := right_ne_zero_of_mul (ht ▸ hz : p*t ≠ 0)
    have ht1 := (gnorm_pos_iff t).mpr ht0
    have ht1' : 0 < (gnorm t : ℝ) := by exact_mod_cast ht1
    have htn : gnorm t < n := by
      rw [← hn,ht,gnorm_mul]
      exact lt_mul_of_one_lt_left ht1 (gnorm_prime_ge_two hp)
    have ht2 := ih _ htn ht0 (fun q hq => hs q (by
      rw [ht,gPrimeFactors_mul hp.ne_zero ht0]; exact mem_union_right _ hq)) rfl
    rw [ht,gnorm_mul,cardFactors_mul hp0.ne' ht1.ne',Nat.cast_add,Nat.cast_mul,
      log_mul hp0'.ne' ht1'.ne']
    linarith only [ht2,hlog,hb]

private lemma om_rough {X k B : ℕ} {A : ℝ} (hX : 4 ≤ X) (hA : 64 ≤ A) (hk : 1 ≤ k)
    (hY : 2 ≤ scale X A k) (hB : 8*A ≤ B)
    {z d r : GaussianInt} (hz : z ≠ 0) (hzd : z = d*r) (hzX : gnorm z ≤ 4 * X)
    (hs : ∀ p ∈ gPrimeFactors r, sqrt (scale X A k) < (gnorm p : ℝ)) :
    |om z - om (primary d)| ≤ (B:ℤ) * k := by
  have hd := left_ne_zero_of_mul (hzd ▸ hz : d*r ≠ 0)
  have hr := right_ne_zero_of_mul (hzd ▸ hz : d*r ≠ 0)
  have hgd := (gnorm_pos_iff d).mpr hd
  have hgr := (gnorm_pos_iff r).mpr hr
  rw [om, om, hzd, gnorm_mul, gnorm_primary, ← cardFactors_apply, ← cardFactors_apply,
    cardFactors_mul hgd.ne' hgr.ne', Nat.cast_add, add_sub_cancel_left,
    abs_of_nonneg (Int.natCast_nonneg _)]
  have ha : 0 < A := by linarith
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hX' : (4:ℝ) ≤ X := by exact_mod_cast hX
  have hx := log_pos (by linarith : 1 < (X:ℝ))
  have hle : (gnorm r : ℝ) ≤ (X:ℝ)^2 := by
    have hle' : gnorm r ≤ X^2 := (gnorm_le_of_dvd hz ⟨d, by rw [mul_comm, ← hzd]⟩).trans
      (hzX.trans (by nlinarith))
    exact_mod_cast hle'
  have hl := log_le_log (by exact_mod_cast hgr : 0 < (gnorm r:ℝ)) hle
  rw [log_pow] at hl
  push_cast at hl
  have hw := rough_weight hY hr hs
  rw [scale, log_exp, ← mul_div_assoc] at hw
  have hw' : (cardFactors (gnorm r):ℝ) * log X / (A * k) ≤ 8 * log X :=
    hw.trans (by linarith)
  rw [div_le_iff₀ (by positivity)] at hw'
  have hfinal : (cardFactors (gnorm r) : ℝ) ≤ (B : ℝ) * k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hB hk'.le)
    apply le_of_mul_le_mul_right _ hx
    linarith only [hw']
  exact_mod_cast hfinal

private lemma shifted_norm (X : ℕ) (z : GaussianInt) (hx : 4 ≤ X) (hz : gnorm z ≤ X) :
    gnorm (z+1) ≤ 4 * X := by
  have h : (gnorm z : ℝ) ≤ X := by exact_mod_cast hz
  have h4 : (4:ℝ) ≤ X := by exact_mod_cast hx
  have ht : (gnorm (z+1) : ℝ) ≤ 4 * X := by
    rw [gnorm_eq_real] at h ⊢
    change ((z.re+1:ℤ):ℝ)^2 + ((z.im+0:ℤ):ℝ)^2 ≤ 4 * X
    push_cast
    nlinarith [sq_nonneg ((z.re : ℝ)-1), sq_nonneg (z.im : ℝ)]
  exact_mod_cast ht

theorem prefix_main : ∀ A : ℝ, 64 ≤ A → ∃ B : ℕ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X → Pre X A B := by
  intro A hA
  have ha : 0 < A := by linarith
  refine ⟨⌈8*A⌉₊, max 4 ⌈exp (A * log 2)⌉₊, ?_⟩
  intro X hX z hz
  have hx : 4 ≤ X := (le_max_left _ _).trans hX
  have hx' : (4:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : 0 < (X:ℝ) := by linarith
  have hY : 2 ≤ scale X A 1 := by
    have hl : exp (A * log 2) ≤ X := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans hX))
    have hh := log_le_log (exp_pos _) hl
    rw [log_exp] at hh
    rw [scale, Nat.cast_one, mul_one, ← exp_log (show (0:ℝ) < 2 by norm_num),
      exp_le_exp, le_div_iff₀ ha, mul_comm]
    exact hh
  have hlim : (gnorm 1 : ℝ) ≤ limX X := by
    rw [gnorm_one,Nat.cast_one,limX,one_le_exp_iff]
    exact div_nonneg (log_nonneg (by linarith)) (by norm_num)
  obtain ⟨hball,hz0,hz1⟩ := mem_filter.mp hz
  have hz' : z+1 ≠ 0 := fun h => hz1 (eq_neg_of_add_eq_zero_left h)
  have hzz := mul_ne_zero hz0 hz'
  obtain ⟨m,r,k,hmr,hk,hy,hl,hk1,hs,ht⟩ :=
    take_small hA hY 1 (z*(z+1)) one_ne_zero hzz hlim (by simp [gPrimeFactors_one])
  rw [one_mul] at hmr
  obtain ⟨d,e,hd,he,hde⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show m ∣ z*(z+1) from ⟨r,hmr⟩)
  obtain ⟨u,hu⟩ := hd
  obtain ⟨v,hv⟩ := he
  have hd0 := left_ne_zero_of_mul (hu ▸ hz0 : d*u ≠ 0)
  have hu0 := right_ne_zero_of_mul (hu ▸ hz0 : d*u ≠ 0)
  have he0 := left_ne_zero_of_mul (hv ▸ hz' : e*v ≠ 0)
  have hv0 := right_ne_zero_of_mul (hv ▸ hz' : e*v ≠ 0)
  have hr : r = u*v := by
    apply mul_left_cancel₀ (mul_ne_zero hd0 he0)
    rw [← hde,← hmr,hde,mul_mul_mul_comm d e u v,← hu,← hv]
  rw [hde, gPrimeFactors_mul hd0 he0] at hs
  rw [hr, gPrimeFactors_mul hu0 hv0] at ht
  have htu : ∀ p ∈ gPrimeFactors u, sqrt (scale X A k) < (gnorm p:ℝ) :=
    fun p hp => ht p (mem_union_left _ hp)
  have htv : ∀ p ∈ gPrimeFactors v, sqrt (scale X A k) < (gnorm p:ℝ) :=
    fun p hp => ht p (mem_union_right _ hp)
  refine ⟨k,hk,hy,primary d,primary e,?_,?_,
    om_rough hx hA hk hy (Nat.le_ceil _) hz0 hu ((mem_gBall.mp hball).trans (by omega)) htu,
    om_rough hx hA hk hy (Nat.le_ceil _) hz' hv (shifted_norm X z hx (mem_gBall.mp hball)) htv⟩
  · refine ⟨⟨isPrimary_primary hd0,?_⟩,⟨isPrimary_primary he0,?_⟩,?_,?_⟩
    · rw [gPrimeFactors_primary]
      exact fun p hp => hs p (mem_union_left _ hp)
    · rw [gPrimeFactors_primary]
      exact fun p hp => hs p (mem_union_right _ hp)
    · rw [gnorm_primary,gnorm_primary,← Nat.cast_mul,← gnorm_mul,← hde]
      exact hl
    · have hd' : 0 < (gnorm d:ℝ) := by exact_mod_cast (gnorm_pos_iff d).mpr hd0
      have he' : 0 < (gnorm e:ℝ) := by exact_mod_cast (gnorm_pos_iff e).mpr he0
      rw [gnorm_primary,gnorm_primary,← log_mul hd'.ne' he'.ne',← Nat.cast_mul,
        ← gnorm_mul,← hde]
      exact hk1
  · refine mem_filter.mpr ⟨hball, (primary_associated d).dvd.trans ⟨u,hu⟩,
      (primary_associated e).dvd.trans ⟨v,hv⟩, ?_⟩
    intro p hp hpy hpd
    constructor
    · rw [hu]
      intro h
      rcases hp.2.dvd_or_dvd h with hd | hu'
      · exact hpd (dvd_mul_of_dvd_left (hd.trans (primary_associated d).symm.dvd) _)
      · exact (htu p (mem_gPrimeFactors.mpr ⟨hu0,hp,hu'⟩)).not_ge hpy
    · rw [hv]
      intro h
      rcases hp.2.dvd_or_dvd h with he | hv'
      · exact hpd (dvd_mul_of_dvd_right (he.trans (primary_associated e).symm.dvd) _)
      · exact (htv p (mem_gPrimeFactors.mpr ⟨hv0,hp,hv'⟩)).not_ge hpy

end
end AnonFourJointGConc

namespace AnonFourJointGConc
noncomputable section
open Real Finset

lemma ll_four {X : ℕ} (h : 4 ≤ X) : 0 < log (log (X : ℝ)) := by
  apply log_pos
  have hh := log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ X by norm_num; exact_mod_cast h)
  rw [log_pow] at hh
  norm_num at hh
  linarith [log_two_gt_d9]

lemma ll_y {y : ℝ} (h : 2 ≤ y) : 1/4 ≤ 1 + log (log y) := by
  have h1 : (1/2:ℝ) ≤ log y := by linarith [log_le_log (by norm_num : (0:ℝ) < 2) h,log_two_gt_d9]
  have h2 := log_le_log (by norm_num : (0:ℝ) < 1/2) h1
  rw [one_div, log_inv] at h2
  linarith [log_two_lt_d9]

lemma union_scale (A : ℝ) (ha : 64 ≤ A) :
    ∃ H : ℝ, 0 < H ∧ ∀ X : ℕ, 4 ≤ X → 0 < Real.log (Real.log X) ∧
    ∀ S : Finset ℕ, (∀ k ∈ S, 1 ≤ k ∧ 2 ≤ scale X A k) →
    (∑ k ∈ S, ((k:ℝ)^2 * Real.exp (-(k:ℝ)/1024)) / (1 + Real.log (Real.log (scale X A k)))) ≤
        H / Real.log (Real.log X) ∧
    (∑ k ∈ S, ((k:ℝ)^2 * Real.exp (-(k:ℝ)/1024)) / Real.sqrt (1 + Real.log (Real.log (scale X A k)))) ≤
        H / Real.sqrt (Real.log (Real.log X)) := by
  have ha' : 0 < A := by linarith
  let R (k : ℕ) := (k:ℝ)^3 * exp (-(1/1024) * k)
  have rs : Summable R := Real.summable_pow_mul_exp_neg_nat_mul 3 (by norm_num)
  have rp (k : ℕ) : 0 ≤ R k := by unfold R; positivity
  have rp' : 0 ≤ ∑' k, R k := tsum_nonneg rp
  refine ⟨5*A*((∑' k, R k)+1),by positivity,?_⟩
  intro X hx
  have hu := ll_four hx
  have hl : 0 < log (X:ℝ) := log_pos (by exact_mod_cast (show 1 < X by omega))
  refine ⟨hu,?_⟩
  intro S hs
  have upper : ∑ k ∈ S, 5*A*R k ≤ 5*A*((∑' k, R k)+1) := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((rs.sum_le_tsum S (fun k _ => rp k)).trans
      (le_add_of_nonneg_right zero_le_one)) (by positivity)
  have rr (k : ℕ) (hk : k ∈ S) :
      let U := log (log X)
      let V := 1 + log (log (scale X A k))
      0 < V ∧ U ≤ 5*A*k*V ∧ sqrt U ≤ 5*A*k*sqrt V := by
    dsimp only
    obtain ⟨hk1,hY⟩ := hs k hk
    have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk1
    have hAK : 1 ≤ A*k := one_le_mul_of_one_le_of_one_le (by linarith) hkr
    have ht := ll_y hY
    have ht' : 0 < 1 + log (log (scale X A k)) := by linarith
    have hu' : log (log X) = log (log (scale X A k)) + log (A*k) := by
      rw [scale, log_exp, log_div hl.ne' (by positivity)]
      ring
    have hle : log (log X) ≤ 5*A*k*(1 + log (log (scale X A k))) := by
      have hh := log_le_sub_one_of_pos (show 0 < A*k by linarith)
      nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ A*k by linarith),
        mul_nonneg (sub_nonneg.mpr hAK) ht'.le]
    refine ⟨ht',hle,(sqrt_le_sqrt hle).trans ?_⟩
    rw [sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ (by nlinarith) (by decide)⟩) (sqrt_nonneg _)
  constructor
  · rw [le_div_iff₀ hu, sum_mul]
    refine le_trans (sum_le_sum fun k hk => ?_) upper
    obtain ⟨hV,huv,_⟩ := rr k hk
    refine (mul_le_mul_of_nonneg_left huv (by positivity)).trans ?_
    unfold R
    rw [show -(1/1024:ℝ) * k = -(k:ℝ)/1024 by ring]
    field_simp
    exact le_of_eq (by ring)
  · rw [le_div_iff₀ (Real.sqrt_pos.2 hu), sum_mul]
    refine le_trans (sum_le_sum fun k hk => ?_) upper
    obtain ⟨hV,_,huv⟩ := rr k hk
    have hv := Real.sqrt_pos.mpr hV
    refine (mul_le_mul_of_nonneg_left huv (by positivity)).trans ?_
    unfold R
    rw [show -(1/1024:ℝ) * k = -(k:ℝ)/1024 by ring]
    field_simp
    exact le_of_eq (by ring)

end
end AnonFourJointGConc

namespace AnonFourJointGConc
noncomputable section
open GaussianChen Finset Real
open scoped Classical

private def rad (B k : ℕ) : ℝ := (4*(B:ℝ)+1)*k

private def width (Y : ℝ) := 1 + log (log Y)

private lemma width_pos {Y : ℝ} (hy : 2 ≤ Y) : 0 < width Y := by
  exact lt_of_lt_of_le (by norm_num) (ll_y hy)

private lemma weight_nonneg (Y : ℝ) (d : GaussianInt) : 0 ≤ AnonFourJointGA.atomW Y d := by
  unfold AnonFourJointGA.atomW
  apply mul_nonneg (by positivity)
  exact prod_nonneg fun _ _ => by positivity

/-- Select only finitely many witnesses, retaining the full fibers over
the selected values for subsequent estimates. -/
private lemma cover {α β : Type} (S : Finset α) (R : α → β → Prop)
    (h : ∀ z ∈ S, ∃ i, R z i) :
    ∃ T : Finset β, (∀ i ∈ T, ∃ z ∈ S, R z i) ∧
      (S.card:ℝ) ≤ ∑ i ∈ T, ((S.filter (fun z => R z i)).card:ℝ) := by
  let f (z : S) := Classical.choose (h z z.property)
  let T := S.attach.image f
  refine ⟨T, ?_, ?_⟩
  · intro i hi
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    exact ⟨z,z.property,Classical.choose_spec (h z z.property)⟩
  · have hsub : S ⊆ T.biUnion (fun i => S.filter (fun z => R z i)) := by
      intro z hz
      exact mem_biUnion.mpr ⟨f ⟨z,hz⟩,mem_image_of_mem f (mem_attach _ _),
        mem_filter.mpr ⟨hz,Classical.choose_spec (h z hz)⟩⟩
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le

private lemma band {C Y : ℝ} (hc : 0 < C) (hat : Atom C) (hy : 2 ≤ Y)
    (S : Finset GaussianInt) (hs : ∀ d ∈ S, sm Y d) (B k : ℕ) (hk : 1 ≤ k) (a : ℤ)
    (hb : ∀ d ∈ S, |om d - a| ≤ 2*(B:ℤ)*k) :
    ∑ d ∈ S, AnonFourJointGA.atomW Y d ≤ rad B k * (C * log Y / sqrt (width Y)) := by
  let t := 2*(B:ℤ)*k
  let J := Icc (a-t) (a+t)
  have hj : ∀ d ∈ S, om d ∈ J := by
    intro d hd
    have h := abs_le.mp (hb d hd)
    unfold J t
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hcard : (J.card:ℝ) ≤ rad B k := by
    have h : (J.card:ℤ) ≤ (4*(B:ℤ)+1)*k := by
      rw [show J = Icc (a-t) (a+t) from rfl, Int.card_Icc]
      unfold t
      have h0 : (0:ℤ) ≤ B*k := by positivity
      rw [Int.toNat_of_nonneg (by nlinarith)]
      have hk' : (1:ℤ) ≤ k := by exact_mod_cast hk
      nlinarith
    unfold rad
    exact_mod_cast h
  rw [← sum_fiberwise_of_maps_to hj (AnonFourJointGA.atomW Y)]
  have hlog : 0 < log Y := Real.log_pos (by linarith)
  refine le_trans (b := ∑ _i ∈ J, C * log Y / sqrt (width Y)) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    exact (hat Y hy _ (fun d hd => hs d (mem_filter.mp hd).1)).2 i.toNat
      (fun d hd => by
        have he : ((gnorm d).primeFactorsList.length : ℤ) = i := (mem_filter.mp hd).2
        omega)
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)

private def valid (X : ℕ) (A : ℝ) (B k : ℕ) (z d e : GaussianInt) : Prop :=
  good X (scale X A k) k d e ∧ z ∈ plate X (scale X A k) d e ∧
  |om z - om d| ≤ (B:ℤ)*k ∧ |om (z+1) - om e| ≤ (B:ℤ)*k

private def coeff (X : ℕ) (Y K : ℝ) (k : ℕ) :=
  K * X * exp (-(k:ℝ)/1024) / (log Y)^2

private lemma sum_d {A K C : ℝ} {B k X : ℕ}
    (hc : 0 < C) (hk : 0 < K) (hat : Atom C) (hbound : Bound X A K)
    (h1 : 1 ≤ k) (hy : 2 ≤ scale X A k)
    (S : Finset GaussianInt) (d : GaussianInt) (a : ℤ)
    (hw : ∀ z ∈ S, ∃ e, valid X A B k z d e)
    (hband : ∀ z ∈ S, ∀ e, valid X A B k z d e → |om e - a| ≤ 2*(B:ℤ)*k) :
    let Y := scale X A k
    (S.card:ℝ) ≤ coeff X Y K k * AnonFourJointGA.atomW Y d *
      (rad B k * (C * log Y / sqrt (width Y))) := by
  let Y := scale X A k
  obtain ⟨E,hE,he⟩ := cover S (fun z e => valid X A B k z d e) hw
  have hsm (e : GaussianInt) (h : e ∈ E) : sm Y e := by
    obtain ⟨z,_,hz⟩ := hE e h
    exact hz.1.2.1
  have hbe : ∑ e ∈ E, AnonFourJointGA.atomW Y e ≤ rad B k * (C * log Y / sqrt (width Y)) := by
    refine band hc hat hy E hsm B k h1 a ?_
    intro e h
    obtain ⟨z,hz,hv⟩ := hE e h
    exact hband z hz e hv
  refine he.trans (le_trans (b := coeff X Y K k * AnonFourJointGA.atomW Y d * ∑ e ∈ E, AnonFourJointGA.atomW Y e) ?_
    (mul_le_mul_of_nonneg_left hbe (mul_nonneg (by unfold coeff; positivity) (weight_nonneg _ _))))
  rw [mul_sum]
  refine sum_le_sum fun e h => ?_
  obtain ⟨z,_,hz⟩ := hE e h
  refine le_trans ?_ (hbound k h1 hy d e hz.1)
  exact Nat.cast_le.mpr (card_le_card (fun _ ht => (mem_filter.mp ht).2.2.1))

private lemma sum_k {A K C : ℝ} {B k X : ℕ}
    (hc : 0 < C) (hk : 0 < K) (hat : Atom C) (hbound : Bound X A K)
    (h1 : 1 ≤ k) (hy : 2 ≤ scale X A k)
    (S : Finset GaussianInt) (center : GaussianInt → ℤ)
    (hw : ∀ z ∈ S, ∃ d e, valid X A B k z d e)
    (hband : ∀ z ∈ S, ∀ d e, valid X A B k z d e → |om e - center d| ≤ 2*(B:ℤ)*k)
    (M : ℝ) (hd : ∀ D : Finset GaussianInt,
      (∀ d ∈ D, ∃ z ∈ S, ∃ e, valid X A B k z d e) →
      ∑ d ∈ D, AnonFourJointGA.atomW (scale X A k) d ≤ M) :
    let Y := scale X A k
    (S.card:ℝ) ≤ coeff X Y K k * M * (rad B k * (C * log Y / sqrt (width Y))) := by
  let Y := scale X A k
  obtain ⟨D,hD,he⟩ := cover S (fun z d => ∃ e, valid X A B k z d e) hw
  have hlog : 0 < log Y := Real.log_pos (by unfold Y; linarith)
  have hrad : 0 ≤ rad B k := by unfold rad; positivity
  refine he.trans (le_trans (b := coeff X Y K k * (∑ d ∈ D, AnonFourJointGA.atomW Y d) *
    (rad B k * (C * log Y / sqrt (width Y)))) ?_ ?_)
  · rw [mul_sum, sum_mul]
    refine sum_le_sum fun d _ => ?_
    apply sum_d hc hk hat hbound h1 hy _ d (center d)
    · exact fun z hz => (mem_filter.mp hz).2
    · exact fun z hz e hv => hband z (mem_filter.mp hz).1 d e hv
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hd D hD) (by unfold coeff; positivity)) (by positivity)

private def Uconst (K C : ℝ) (B : ℕ) := K * ((4*(B:ℝ)+1)*C)^2

private lemma level_joint {A K C : ℝ} {B k X : ℕ}
    (hc : 0 < C) (hk : 0 < K) (hat : Atom C) (hbound : Bound X A K)
    (h1 : 1 ≤ k) (hy : 2 ≤ scale X A k)
    (S : Finset GaussianInt) (hw : ∀ z ∈ S, ∃ d e, valid X A B k z d e)
    (a b : ℤ) (hs : ∀ z ∈ S, om z = a ∧ om (z+1) = b) :
    (S.card:ℝ) ≤ Uconst K C B * X *
      (((k:ℝ)^2 * exp (-(k:ℝ)/1024)) / width (scale X A k)) := by
  let Y := scale X A k
  let M := rad B k * (C * log Y / sqrt (width Y))
  have h0 : (0:ℤ) ≤ B*k := by positivity
  have he (z : GaussianInt) (hz : z ∈ S) (d e : GaussianInt) (hv : valid X A B k z d e) :
      |om e - b| ≤ 2*(B:ℤ)*k := by
    rw [abs_sub_comm, ← (hs z hz).2]
    exact hv.2.2.2.trans (by nlinarith)
  have hsm (D : Finset GaussianInt) (hd : ∀ d ∈ D, ∃ z ∈ S, ∃ e, valid X A B k z d e) :
      ∑ d ∈ D, AnonFourJointGA.atomW Y d ≤ M := by
    refine band hc hat hy D ?_ B k h1 a ?_
    · intro d h
      obtain ⟨z,_,e,hv⟩ := hd d h
      exact hv.1.1
    · intro d h
      obtain ⟨z,hz,e,hv⟩ := hd d h
      rw [abs_sub_comm, ← (hs z hz).1]
      exact hv.2.2.1.trans (by nlinarith)
  refine (sum_k hc hk hat hbound h1 hy S (fun _ => b) hw he M hsm).trans_eq ?_
  have hlog : 0 < log Y := Real.log_pos (by unfold Y; linarith)
  have hsq := Real.sq_sqrt (width_pos hy).le
  have hsqrt := Real.sqrt_pos.mpr (width_pos hy)
  dsimp only [M, Y, coeff, rad, Uconst] at *
  conv_rhs => rw [← hsq]
  field_simp

private lemma level_diff {A K C : ℝ} {B k X : ℕ}
    (hc : 0 < C) (hk : 0 < K) (hat : Atom C) (hbound : Bound X A K)
    (h1 : 1 ≤ k) (hy : 2 ≤ scale X A k)
    (S : Finset GaussianInt) (hw : ∀ z ∈ S, ∃ d e, valid X A B k z d e)
    (m : ℤ) (hs : ∀ z ∈ S, om (z+1) - om z = m) :
    (S.card:ℝ) ≤ Uconst K C B * X *
      (((k:ℝ)^2 * exp (-(k:ℝ)/1024)) / sqrt (width (scale X A k))) := by
  let Y := scale X A k
  let M := rad B k * (C * log Y)
  have hlog : 0 < log Y := Real.log_pos (by unfold Y; linarith)
  have he (z : GaussianInt) (hz : z ∈ S) (d e : GaussianInt) (hv : valid X A B k z d e) :
      |om e - (m + om d)| ≤ 2*(B:ℤ)*k := by
    have hde := abs_le.mp hv.2.2.1
    have hef := abs_le.mp hv.2.2.2
    rw [← hs z hz, abs_le]
    constructor <;> linarith
  have hsm (D : Finset GaussianInt) (hd : ∀ d ∈ D, ∃ z ∈ S, ∃ e, valid X A B k z d e) :
      ∑ d ∈ D, AnonFourJointGA.atomW Y d ≤ M := by
    have ht (d : GaussianInt) (h : d ∈ D) : sm Y d := by
      obtain ⟨z,_,e,hv⟩ := hd d h
      exact hv.1.1
    refine (hat Y hy D ht).1.trans (le_mul_of_one_le_left (by positivity) ?_)
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) B])
      (by exact_mod_cast h1)
  refine (sum_k hc hk hat hbound h1 hy S (fun d => m + om d) hw he M hsm).trans_eq ?_
  have hsqrt := Real.sqrt_pos.mpr (width_pos hy)
  dsimp only [M, Y, coeff, rad, Uconst] at *
  field_simp

private def level (X : ℕ) (A : ℝ) (B : ℕ) (z : GaussianInt) (k : ℕ) : Prop :=
  1 ≤ k ∧ 2 ≤ scale X A k ∧ ∃ d e, valid X A B k z d e

private lemma collect {A K C H : ℝ} {X B : ℕ} (hk : 0 < K)
    (hpre : Pre X A B) (S : Finset GaussianInt) (hs : S ⊆ full X)
    (g : ℝ → ℝ)
    (hscale : ∀ T : Finset ℕ, (∀ k ∈ T, 1 ≤ k ∧ 2 ≤ scale X A k) →
      (∑ k ∈ T, ((k:ℝ)^2 * exp (-(k:ℝ)/1024)) / g (width (scale X A k))) ≤ H / g (log (log X)))
    (hlev : ∀ k : ℕ, 1 ≤ k → 2 ≤ scale X A k → ∀ V : Finset GaussianInt, V ⊆ S →
      (∀ z ∈ V, ∃ d e, valid X A B k z d e) →
      (V.card:ℝ) ≤ Uconst K C B * X *
        (((k:ℝ)^2 * exp (-(k:ℝ)/1024)) / g (width (scale X A k)))) :
    (S.card:ℝ) ≤ Uconst K C B * H * X / g (log (log X)) := by
  obtain ⟨T,hT,hc⟩ := cover S (level X A B) (fun z hz => hpre z (hs hz))
  have ht (k : ℕ) (h : k ∈ T) : 1 ≤ k ∧ 2 ≤ scale X A k := by
    obtain ⟨z,_,hk'⟩ := hT k h
    exact ⟨hk'.1,hk'.2.1⟩
  refine hc.trans (le_trans ?_ ((mul_le_mul_of_nonneg_left (hscale T ht)
    (show 0 ≤ Uconst K C B * X by unfold Uconst; positivity)).trans_eq (by ring)))
  rw [mul_sum]
  refine sum_le_sum fun k h => ?_
  exact hlev k (ht k h).1 (ht k h).2 _ (filter_subset _ _)
    (fun _ hz => (mem_filter.mp hz).2.2.2)

theorem union_main (A K C : ℝ) (B : ℕ) (ha : 64 ≤ A) (hk : 0 < K) (hc : 0 < C)
    (hat : Atom C) :
    ∃ L : ℝ, 0 < L ∧ ∀ X : ℕ, 4 ≤ X → Pre X A B → Bound X A K → finalBound X L := by
  obtain ⟨H,hH,hscale⟩ := union_scale A ha
  refine ⟨Uconst K C B * H, by unfold Uconst; positivity, ?_⟩
  intro X hx hpre hbound
  have hs := (hscale X hx).2
  constructor
  · intro a b
    refine collect hk hpre _ (filter_subset _ _) id (fun T h => (hs T h).1) ?_
    intro k h1 hy V hv hw
    exact level_joint hc hk hat hbound h1 hy V hw a b (fun _ hz => (mem_filter.mp (hv hz)).2)
  · intro m
    refine collect hk hpre _ (filter_subset _ _) Real.sqrt (fun T h => (hs T h).2) ?_
    intro k h1 hy V hv hw
    exact level_diff hc hk hat hbound h1 hy V hw m (fun _ hz => (mem_filter.mp (hv hz)).2)

end
end AnonFourJointGConc

namespace AnonFourJointGConc
noncomputable section
open GaussianChen Finset Real
open scoped Classical

private def pairOf (z : GaussianInt) : ℤ × ℤ := (z.re,z.im)

private lemma pair_inj : Function.Injective pairOf := by
  intro x y he
  exact Zsqrtd.ext (congrArg Prod.fst he) (congrArg Prod.snd he)

private def pairSet (X : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Icc (-(X : ℤ)) (X : ℤ))).filter
    (fun z => z.1^2 + z.2^2 ≤ (X : ℤ) ∧ z ≠ (0,0) ∧ z ≠ (-1,0))

private lemma pair_eq (X : ℕ) : pairSet X = (full X).image pairOf := by
  ext z
  have he (w : GaussianInt) : pairOf w ≠ (0,0) ∧ pairOf w ≠ (-1,0) ↔
      w ≠ 0 ∧ w ≠ -1 := by
    have hz : pairOf 0 = (0,0) := rfl
    have hm : pairOf (-1) = (-1,0) := by simp [pairOf]
    rw [← hz, ← hm,Ne,Ne, pair_inj.eq_iff,pair_inj.eq_iff]
  constructor
  · intro hz
    obtain ⟨_,hn,h0,hm⟩ := mem_filter.mp hz
    let w : GaussianInt := ⟨z.1,z.2⟩
    have hn' : (gnorm w : ℤ) ≤ X := by rw [gnorm_eq_int]; exact hn
    exact mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_gBall.mpr (by exact_mod_cast hn'),
      (he w).mp ⟨h0,hm⟩⟩,rfl⟩
  · intro hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨hn,hne⟩ := mem_filter.mp hw
    have hl : (gnorm w : ℤ) ≤ X := by exact_mod_cast mem_gBall.mp hn
    rw [gnorm_eq_int] at hl
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ?_⟩,
      hl, (he w).mpr hne⟩
    · change -(X:ℤ) ≤ w.re ∧ w.re ≤ (X:ℤ)
      constructor <;> nlinarith [sq_nonneg w.im]
    · change -(X:ℤ) ≤ w.im ∧ w.im ≤ (X:ℤ)
      constructor <;> nlinarith [sq_nonneg w.re]

private lemma full_low {X : ℕ} (hX : 100 ≤ X) : (X : ℝ) ≤ (full X).card := by
  have he : full X = (gBallPos X).erase (-1) := by
    ext z
    simp only [full,gBallPos,mem_filter,mem_erase]
    tauto
  have hc : (gBall X).card ≤ (full X).card + 2 := by
    rw [he,card_gBall_eq_succ_card_gBallPos]
    have hm : (-1:GaussianInt) ∈ gBallPos X :=
      mem_gBallPos.mpr ⟨neg_ne_zero.mpr one_ne_zero, by rw [gnorm_neg,gnorm_one]; omega⟩
    rw [card_erase_of_mem hm]
    omega
  have hc' : ((gBall X).card : ℝ) ≤ (full X).card + 2 := by exact_mod_cast hc
  have ha : (100:ℝ) ≤ X := by exact_mod_cast hX
  have hb := (abs_le.mp (gBall_card_approx X)).1
  have ht : 10 * sqrt (X:ℝ) ≤ (X:ℝ) + 25 := by
    nlinarith [sq_sqrt (show 0 ≤ (X:ℝ) by positivity),sq_nonneg (sqrt (X:ℝ) - 5)]
  nlinarith [pi_gt_three]

private lemma pair_func (w : GaussianInt) :
    ((w.re ^ 2 + w.im ^ 2).toNat.primeFactorsList.length : ℤ) = om w ∧
    (((w.re+1)^2 + w.im ^ 2).toNat.primeFactorsList.length : ℤ) = om (w+1) := by
  have h (z : GaussianInt) :
      ((z.re ^ 2 + z.im ^ 2).toNat.primeFactorsList.length : ℤ) = om z := by
    rw [← gnorm_eq_int,Int.toNat_natCast,om]
  exact ⟨h w, by simpa using h (w+1)⟩

private lemma ratio_out {X : ℕ} (hX : 100 ≤ X) {C d b : ℝ}
    (hC : 0 < C) (hd : 0 ≤ d) (hb : b ≤ C * X / d) :
    b / (full X).card ≤ C / d := by
  have hf := full_low hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  rw [div_le_iff₀ (hx.trans_le hf),div_mul_eq_mul_div]
  exact hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf hC.le) hd)

private lemma end_log {X : ℕ} (hX : 100 ≤ X) : 0 ≤ log (log (X : ℝ)) := by
  have hx : (2:ℝ)^2 ≤ X := by norm_num; exact_mod_cast (show 4 ≤ X by omega)
  have hl := log_le_log (by norm_num) hx
  rw [log_pow] at hl
  push_cast at hl
  exact log_nonneg (by linarith [log_two_gt_d9])

theorem joint_end (h : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → finalBound X C) :
    (by
  classical
  exact
    let S := fun X : ℕ => ((Finset.Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Finset.Icc (-(X : ℤ)) (X : ℤ))).filter (fun z => z.1^2+z.2^2 ≤ (X : ℤ) ∧ z ≠ (0,0) ∧ z ≠ (-1,0))
    let U := fun X : ℕ => Real.log (Real.log X)
    let F := fun x y : ℤ => ((x^2+y^2).toNat.primeFactorsList.length : ℤ)
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ a b : ℤ, ((((S X).filter (fun z => F z.1 z.2 = a ∧ F (z.1+1) z.2 = b)).card : ℝ)/(S X).card) ≤ C / (U X)^(1 : ℝ)) := by
  obtain ⟨C,hC,N,hN⟩ := h
  intro S U F
  refine ⟨C,hC,max N 100,?_⟩
  intro X hX a b
  have h0 := (max_le_iff.mp hX).2
  change (((pairSet X).filter (fun z => F z.1 z.2 = a ∧ F (z.1+1) z.2 = b)).card : ℝ) /
    (pairSet X).card ≤ _
  rw [rpow_one,pair_eq,filter_image,card_image_of_injective _ pair_inj,
    card_image_of_injective _ pair_inj]
  simp only [F,pairOf,(pair_func _).1,(pair_func _).2]
  exact ratio_out h0 hC (end_log h0) ((hN X (max_le_iff.mp hX).1).1 a b)


end
end AnonFourJointGConc

namespace AnonFourJointGConc
theorem close_bound : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → finalBound X C := by
  obtain ⟨A,K,ha,hk,hb⟩ := bound_main raw_main
  obtain ⟨B,N,hn⟩ := prefix_main A ha
  obtain ⟨C,hc,hc'⟩ := AnonFourJointGA.atom_main
  obtain ⟨L,hl,hf⟩ := union_main A K C B ha hk hc hc'
  refine ⟨L,hl,max N 4,?_⟩
  intro X hx
  obtain ⟨hnx,hx4⟩ := max_le_iff.mp hx
  exact hf X hx4 (hn X hnx) (hb X hx4)

end AnonFourJointGConc

theorem Conjectures.Goldbach.Anon04Joint : (by
  classical
  exact
    let S := fun X : ℕ => ((Finset.Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Finset.Icc (-(X : ℤ)) (X : ℤ))).filter (fun z => z.1^2+z.2^2 ≤ (X : ℤ) ∧ z ≠ (0,0) ∧ z ≠ (-1,0))
    let U := fun X : ℕ => Real.log (Real.log X)
    let F := fun x y : ℤ => ((x^2+y^2).toNat.primeFactorsList.length : ℤ)
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ a b : ℤ, ((((S X).filter (fun z => F z.1 z.2 = a ∧ F (z.1+1) z.2 = b)).card : ℝ)/(S X).card) ≤ C / (U X)^(1 : ℝ)) := AnonFourJointGConc.joint_end AnonFourJointGConc.close_bound
