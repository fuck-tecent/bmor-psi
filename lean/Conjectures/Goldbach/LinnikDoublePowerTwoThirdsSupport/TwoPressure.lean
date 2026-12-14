import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureRowsData
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureCoverDefs

/- TwoPressureRowsCheck -/
section

/-! Compute the integer transfer by solving the frequency equation 2j−k=i
at each degree k. This is equivalent to summing all binomial terms in betaZ. -/

namespace Lin2.Pressure
open Finset

private def singleTerm (i : ℤ) (f : ℕ → ℕ → ZI) (k : ℕ) : ZI :=
  let j := (i + k).toNat / 2
  if j ≤ k ∧ 2 * (j : ℤ) - k = i then f k j else 0

private def partialSum (f : ℕ → ZI) : ℕ → ZI
  | 0 => 0
  | n+1 => partialSum f n + f n

private theorem partialSum_spec (f : ℕ → ZI) (n : ℕ) :
    partialSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [partialSum, sum_range_succ, ih]

private theorem singleTerm_spec (i : ℤ) (f : ℕ → ℕ → ZI) (k : ℕ) :
    singleTerm i f k =
      ∑ j ∈ range (k+1), if 2 * (j : ℤ) - k = i then f k j else 0 := by
  unfold singleTerm
  dsimp only
  split
  next h =>
    rw [sum_eq_single_of_mem ((i + k).toNat / 2) (mem_range.mpr (by omega)), ite_eq_left h.2]
    intro j _ hj
    exact ite_eq_right (by omega)
  next h =>
    symm
    exact sum_eq_zero fun j hj => by
      rw [mem_range] at hj
      exact ite_eq_right (by omega)

private def betaOne (u : Dir) (r i : ℤ) : ZI :=
  let t : ZI := (r*u.x, -(r*u.y))
  partialSum (singleTerm i (fun k j =>
      smZ ((((10 : ℕ).factorial / k.factorial : ℕ) : ℤ) * k.choose j *
        (2 * (100*u.l))^(10-k)) (mulZ (powZ t j) (barZ (powZ t (k-j)))))) 10 +
    if i = 0 then (4 * (2*r*u.l)^10, 0) else 0

private theorem betaOne_eq (u : Dir) (r : ℤ) : betaOne u r = betaZ u r := by
  funext i
  simp only [betaOne, betaZ, partialSum_spec, singleTerm_spec]

private def shared (f : ℤ → ZI) (i : ℤ) : ZI :=
  Int.casesOn (motive := fun _ => ZI) i
    (fun n => Nat.casesOn (motive := fun _ => ZI) n (f 0) (fun k => f (.ofNat k.succ)))
    (fun n => Nat.casesOn (motive := fun _ => ZI) n (f (-1)) (fun k => f (.negSucc k.succ)))

private theorem shared_eq (f : ℤ → ZI) : shared f = f := by
  funext i
  cases i with
  | ofNat n | negSucc n => cases n <;> rfl

private def fastGap (w : Row) (u : Dir) (i : ℤ) : ZI :=
  smZ (numH w.h * denZ u) (w.vec i) +
    smZ (-denH) (transferZ (shared (betaOne u w.r)) w.vec i)

private def checkRow (u : Dir) (w : Row) : Bool :=
  u.ok && decide (|w.r| ≤ 133 ∧ 0 ≤ w.h ∧ 10 * slackZ w.vec ≥ S ∧ 0 ≤ slackZ (fastGap w u))

private theorem checkRow_spec (u : Dir) (w : Row) : checkRow u w = w.ok u := by
  have h : fastGap w u = w.gap u := by
    funext i
    rw [fastGap, shared_eq, betaOne_eq, Row.gap]
  rw [checkRow, h, Row.ok]

private theorem valid0 : (rows 0).all (checkRow (net[0]!)) = true := by decide +kernel
private theorem valid1 : (rows 1).all (checkRow (net[1]!)) = true := by decide +kernel
private theorem valid2 : (rows 2).all (checkRow (net[2]!)) = true := by decide +kernel
private theorem valid3 : (rows 3).all (checkRow (net[3]!)) = true := by decide +kernel
private theorem valid4 : (rows 4).all (checkRow (net[4]!)) = true := by decide +kernel
private theorem valid5 : (rows 5).all (checkRow (net[5]!)) = true := by decide +kernel
private theorem valid6 : (rows 6).all (checkRow (net[6]!)) = true := by decide +kernel
private theorem valid7 : (rows 7).all (checkRow (net[7]!)) = true := by decide +kernel
private theorem valid8 : (rows 8).all (checkRow (net[8]!)) = true := by decide +kernel
private theorem valid9 : (rows 9).all (checkRow (net[9]!)) = true := by decide +kernel
private theorem valid10 : (rows 10).all (checkRow (net[10]!)) = true := by decide +kernel
private theorem valid11 : (rows 11).all (checkRow (net[11]!)) = true := by decide +kernel
private theorem valid12 : (rows 12).all (checkRow (net[12]!)) = true := by decide +kernel
private theorem valid13 : (rows 13).all (checkRow (net[13]!)) = true := by decide +kernel
private theorem valid14 : (rows 14).all (checkRow (net[14]!)) = true := by decide +kernel
private theorem valid15 : (rows 15).all (checkRow (net[15]!)) = true := by decide +kernel
private theorem valid16 : (rows 16).all (checkRow (net[16]!)) = true := by decide +kernel
private theorem valid17 : (rows 17).all (checkRow (net[17]!)) = true := by decide +kernel
private theorem valid18 : (rows 18).all (checkRow (net[18]!)) = true := by decide +kernel
private theorem valid19 : (rows 19).all (checkRow (net[19]!)) = true := by decide +kernel
private theorem valid20 : (rows 20).all (checkRow (net[20]!)) = true := by decide +kernel
private theorem valid21 : (rows 21).all (checkRow (net[21]!)) = true := by decide +kernel
private theorem valid22 : (rows 22).all (checkRow (net[22]!)) = true := by decide +kernel
private theorem valid23 : (rows 23).all (checkRow (net[23]!)) = true := by decide +kernel
private theorem valid24 : (rows 24).all (checkRow (net[24]!)) = true := by decide +kernel

private theorem valid (i : ℕ) (hi : i < 25) : (rows i).all (checkRow (net[i]!)) = true := by
  interval_cases i
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
  · exact valid10
  · exact valid11
  · exact valid12
  · exact valid13
  · exact valid14
  · exact valid15
  · exact valid16
  · exact valid17
  · exact valid18
  · exact valid19
  · exact valid20
  · exact valid21
  · exact valid22
  · exact valid23
  · exact valid24

theorem rows_ok (i : ℕ) (w : Row) (hw : w ∈ rows i) : w.ok (net[i]!) = true := by
  have hi : i < 25 := by
    by_contra! h
    rw [rows_empty h] at hw
    exact List.not_mem_nil hw
  rw [← checkRow_spec]
  exact List.all_eq_true.mp (valid i hi) w hw

end Lin2.Pressure

end

/- TwoPressureCoverNet -/
section

/-! Exact integer checks for the directions and horizontal reflection. -/

namespace Lin2.Pressure
open scoped ComplexConjugate

theorem net_ok (i : ℕ) (hi : i < 25) : (net[i]!).ok = true := by
  have h : ∀ j : Fin 25, (net[j.val]!).ok = true := by decide +kernel
  exact h ⟨i, hi⟩

private def mirror (u : Dir) : Dir := ⟨-u.x, u.y, u.l⟩

theorem net_mirror (i : ℕ) (hi : i < 25) : (net[24-i]!).val = -conj (net[i]!).val := by
  have h : ∀ j : Fin 25, net[24-j.val]! = mirror net[j.val]! := by decide +kernel
  have h' : net[24-i]! = mirror net[i]! := h ⟨i, hi⟩
  rw [h']
  simp only [Dir.val, mirror, Int.cast_neg, map_div₀, map_add, map_intCast,
    map_mul, Complex.conj_I, ← neg_div]
  ring

theorem Dir.val_re (u : Dir) : u.val.re = (u.x : ℝ) / u.l := by
  rw [Dir.val, ← Complex.ofReal_intCast u.l, Complex.div_ofReal_re]
  simp

theorem Dir.val_im (u : Dir) : u.val.im = (u.y : ℝ) / u.l := by
  rw [Dir.val, ← Complex.ofReal_intCast u.l, Complex.div_ofReal_im]
  simp

end Lin2.Pressure

end

/- TwoPressureBeta -/
section

/-! Integer realization of the Fourier coefficients defined in
BlueLinnikSubpowerTripleVariance.BinaryPressure. -/

namespace Lin2.Pressure
open Finset
open scoped ComplexConjugate

private theorem direction_num (u : Dir) (r : ℤ) (hl : 0 < u.l) :
    valZ (r*u.x, -(r*u.y)) = (100 * (u.l : ℂ)) * ((r : ℂ) / 100 * conj u.val) := by
  have h : (u.l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [Dir.val, valZ, map_div₀, map_add, map_mul, map_intCast, Complex.conj_I,
    Int.cast_mul, Int.cast_neg]
  field_simp

private theorem term_scale {k j : ℕ} (hk : k ≤ 10) (hj : j ≤ k)
    (D s : ℂ) (hD : conj D = D) :
    ((((10 : ℕ).factorial / k.factorial : ℕ) : ℂ) * (k.choose j : ℂ) * (2 * D)^(10-k)) *
      ((D*s)^j * conj ((D*s)^(k-j))) =
      ((10 : ℕ).factorial : ℂ) * (2 * D)^10 *
        (((k.choose j : ℂ) / (2^k * (k.factorial : ℂ))) * s^j * (conj s)^(k-j)) := by
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hp : (2*D)^10 = (2*D)^(10-k) * (2^k * (D^j * D^(k-j))) := by
    rw [← pow_add, Nat.add_sub_cancel' hj, ← mul_pow, ← pow_add, Nat.sub_add_cancel hk]
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hk) hf, hp, map_pow, map_mul, hD,
    mul_pow D s, mul_pow D (conj s)]
  field_simp

private theorem tail_scale (u : Dir) (r : ℤ) (s : ℂ) (hn : ‖s‖ = |(r : ℝ)| / 100) :
    valZ (4 * (2*r*u.l)^10, 0) =
      (denZ u : ℂ) * ((4 * ‖s‖ ^ 10 / ((10 : ℕ).factorial : ℝ) : ℝ) : ℂ) := by
  have hf : ((10 : ℕ).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero 10
  rw [hn, div_pow, Even.pow_abs (by decide : Even 10)]
  simp only [valZ, denZ, Int.cast_zero, zero_mul, add_zero]
  push_cast
  field_simp

theorem betaZ_eq (u : Dir) (r : ℤ) (hl : 0 < u.l)
    (hn : ‖(r : ℂ) / 100 * conj u.val‖ = |(r : ℝ)| / 100) (i : ℤ) :
    valZ (betaZ u r i) = (denZ u : ℂ) * GBLin.Pressure.beta ((r : ℂ) / 100 * conj u.val) i := by
  unfold betaZ GBLin.Pressure.beta
  dsimp only
  rw [valZ_add, mul_add]
  apply congrArg₂ (· + ·)
  · rw [valZ_sum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [valZ_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    split_ifs
    · rw [valZ_smZ, valZ_mulZ, valZ_barZ, valZ_powZ, valZ_powZ, direction_num u r hl]
      simp only [denZ, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
      exact term_scale (Nat.le_of_lt (mem_range.mp hk)) (Nat.lt_succ_iff.mp (mem_range.mp hj))
        (100 * (u.l : ℂ)) _ (by rw [map_mul, map_ofNat, map_intCast])
    · rw [valZ_zero, mul_zero]
  · split_ifs
    · exact tail_scale u r _ hn
    · rw [valZ_zero, mul_zero]

end Lin2.Pressure

end

/- TwoPressureAnalytic -/
section

/-! A positive Fourier polynomial supersolution for the binary transfer.
The integral computations are adapted from GBLin.Pressure in
BlueLinnikSubpowerTripleVariance.BinaryPressure (PressureTransfer and
PressureAssemble). The extra initial step has multiplier one. -/

namespace Lin2.Pressure
open Finset MeasureTheory GBLin.Pressure LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate

private lemma ph_integer (i : ℤ) : GBLin.ph i = 1 := by
  unfold GBLin.ph
  convert Complex.exp_int_mul_two_pi_mul_I i using 2
  push_cast
  ring

private lemma int_ph (i : ℤ) :
    (∫ t in (0 : ℝ)..1, GBLin.ph ((i : ℝ) * t)) = if i = 0 then 1 else 0 := by
  by_cases hi : i = 0
  · simp [hi, GBLin.ph]
  have hn : (i : ℝ) ≠ 0 := by exact_mod_cast hi
  have hc : ((↑(2 * Real.pi * (i : ℝ)) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hn)) Complex.I_ne_zero
  have hp := ph_integer i
  unfold GBLin.ph at hp ⊢
  refine Eq.trans (intervalIntegral.integral_congr (g := fun t : ℝ =>
     Complex.exp (((↑(2 * Real.pi * (i : ℝ)) : ℂ) * Complex.I) * t)) (fun t _ => ?_)) ?_
  · congr 1
    push_cast
    ring
  rw [integral_exp_mul_complex hc]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hp,
    sub_self, zero_div, hi, ite_false]

private lemma int_E (v : ℤ → ℂ) : (∫ t in (0 : ℝ)..1, (E v t).re) = (v 0).re := by
  have hv : (∫ t in (0 : ℝ)..1, E v t) = v 0 := by
    unfold GBLin.Pressure.E
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      (show Continuous (fun t : ℝ => v i * GBLin.ph ((i:ℝ)*t)) by
        unfold GBLin.ph; fun_prop).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul, int_ph, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  rw [← hv, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact integral_re ((continuous_E v).integrableOn_Icc (a := 0) (b := 1) |>.mono_set
    Set.Ioc_subset_Icc_self)

private lemma E_d0 (t : ℝ) : E d0 t = 1 := by
  unfold GBLin.Pressure.E d0
  rw [sum_eq_single_of_mem 0 (by simp) (fun i _ hi => by simp [hi])]
  simp [GBLin.ph]

private lemma T_d0 : T d0 d0 = d0 := by
  funext m
  unfold T d0
  rw [sum_eq_single_of_mem 0 (by simp) (fun i _ hi => by simp [hi])]
  simp only [ite_true, one_mul, sub_zero]
  split_ifs <;> first | rfl | omega

private lemma step_re (s : ℂ) (v : ℤ → ℂ) (x : ℝ) :
    (E (T (beta s) v) x).re =
      ((E v (x/2)).re * TB s (x/2) + (E v ((x+1)/2)).re * TB s ((x+1)/2)) / 2 := by
  rw [← trf_avg_E, ← TB_eq_E, ← TB_eq_E]
  simp only [Complex.div_ofNat_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

private lemma chain_bound (s : ℂ) (hs : ‖s‖ ≤ 4/3) (h : ℝ) (v : ℤ → ℂ)
    (hv : ∀ t : ℝ, (v 0).re ≤ 10 * (E v t).re)
    (hg : ∀ t : ℝ, (E (T (beta s) v) t).re ≤ Real.exp h * (E v t).re)
    (n : ℕ) (x : ℝ) :
    (v 0).re * (E (chain (fun _ => beta s) d0 n) x).re ≤
      (10 * Real.exp (n * h)) * (E v x).re := by
  induction n generalizing x with
  | zero => simpa only [chain, E_d0, Complex.one_re, mul_one, Nat.cast_zero, zero_mul,
      Real.exp_zero] using hv x
  | succ n ih =>
    have hb (y : ℝ) : 0 ≤ TB s y := (Real.exp_pos _).le.trans (exp_re_le_TB _ _ hs)
    rw [chain, step_re, Nat.cast_succ, add_mul, one_mul, Real.exp_add]
    calc
      _ ≤ (10 * Real.exp (n * h)) * (E (T (beta s) v) x).re := by
        rw [step_re, ← mul_div_assoc, ← mul_div_assoc, mul_add, mul_add]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        simpa only [mul_assoc] using add_le_add
          (mul_le_mul_of_nonneg_right (ih (x/2)) (hb (x/2)))
          (mul_le_mul_of_nonneg_right (ih ((x+1)/2)) (hb ((x+1)/2)))
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hg x)
        (by positivity : 0 ≤ 10 * Real.exp (n * h))).trans_eq (by ring)

private lemma coeff_bound (s : ℂ) (hs : ‖s‖ ≤ 4/3) (h : ℝ) (v : ℤ → ℂ)
    (h0 : 0 < (v 0).re)
    (hv : ∀ t : ℝ, (v 0).re ≤ 10 * (E v t).re)
    (hg : ∀ t : ℝ, (E (T (beta s) v) t).re ≤ Real.exp h * (E v t).re)
    (n : ℕ) :
    (chain (fun _ => beta s) d0 n 0).re ≤ 10 * Real.exp (n * h) := by
  have hct (w : ℤ → ℂ) : Continuous (fun t : ℝ => (E w t).re) :=
    Complex.continuous_re.comp (continuous_E w)
  have hi := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1) zero_le_one
    ((continuous_const.mul (hct _)).intervalIntegrable _ _)
    ((continuous_const.mul (hct _)).intervalIntegrable _ _)
    (fun t _ => chain_bound s hs h v hv hg n t)
  simp only [Pi.mul_apply] at hi
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_E,
    int_E, mul_comm (10 * Real.exp _)] at hi
  exact le_of_mul_le_mul_left hi h0

private lemma shifted_prod (s : ℂ) (L : ℕ) (t : ℝ) :
    (∏ i ∈ Icc 1 (L+1),
       E (if i = 1 then d0 else beta s) (((2 ^ i : ℕ) : ℝ) * t)) =
    ∏ i ∈ Icc 1 L, E (beta s) ((jump i : ℝ) * t) := by
  induction L with
  | zero => simp [E_d0]
  | succ L ih =>
    rw [prod_Icc_succ_top (by omega : 1 ≤ L+1+1), ih,
      prod_Icc_succ_top (by omega : 1 ≤ L+1), ite_eq_right (by omega : L+1+1 ≠ 1)]
    rfl

private lemma shifted_chain (s : ℂ) (L : ℕ) :
    chain (fun i => if i = 1 then d0 else beta s) d0 (L+1) =
      chain (fun _ => beta s) d0 L := by
  induction L with
  | zero => simp only [chain, ite_true, T_d0]
  | succ L ih =>
    rw [chain, ih, ite_eq_right (by omega : L+1+1 ≠ 1)]
    rfl

private lemma exp_integral_le (s : ℂ) (hs : ‖s‖ ≤ 4/3) (L : ℕ) :
    (∫ t in (0:ℝ)..1,
      Real.exp (∑ i ∈ Icc 1 L, (s * GBLin.ph ((jump i : ℝ) * t)).re)) ≤
    (chain (fun _ => beta s) d0 L 0).re := by
  have hF : Continuous (fun t : ℝ => ∏ i ∈ Icc 1 L, TB s ((jump i : ℝ) * t)) := by
    unfold TB GBLin.ph
    fun_prop
  have hG : Continuous (fun t : ℝ =>
      Real.exp (∑ i ∈ Icc 1 L, (s * GBLin.ph ((jump i : ℝ) * t)).re)) := by
    unfold GBLin.ph
    fun_prop
  have hIc :
      (↑(∫ t in (0:ℝ)..1, ∏ i ∈ Icc 1 L, TB s ((jump i : ℝ) * t)) : ℂ) =
        chain (fun _ => beta s) d0 L 0 := by
    rw [← intervalIntegral.integral_ofReal, ← shifted_chain,
      ← integral_prod_E (L+1) (fun i => if i = 1 then d0 else beta s)]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [Complex.ofReal_prod, TB_eq_E, shifted_prod]
  rw [← hIc, Complex.ofReal_re]
  refine intervalIntegral.integral_mono_on zero_le_one (hG.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _) (fun t _ => ?_)
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun _ _ => exp_re_le_TB _ _ hs)

private lemma z_exponent (u : ℂ) (q : ℝ) (L : ℕ) (t : ℝ) :
    (L : ℝ) * (q * (conj u * z L t).re) =
      ∑ i ∈ Icc 1 L, ((q * conj u) * GBLin.ph ((jump i : ℝ) * t)).re := by
  by_cases hL : L = 0
  · simp [hL]
  have he : (L : ℂ) * z L t = ∑ i ∈ Icc 1 L, GBLin.ph ((jump i : ℝ) * t) := by
    rw [z, mul_inv_cancel_left₀ (by exact_mod_cast hL : (L : ℂ) ≠ 0)]
    rfl
  rw [← Complex.re_sum, ← mul_sum, ← he,
    show (q * conj u) * ((L:ℂ)*z L t) = ((L:ℝ):ℂ) * (q:ℂ) * (conj u * z L t) by
      push_cast; ring, ← Complex.ofReal_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_assoc]

theorem bound_of_supersolution {u : ℂ} {q h : ℝ} (hs : ‖(q : ℂ) * conj u‖ ≤ 4/3)
    (v : ℤ → ℂ) (h0 : 0 < (v 0).re)
    (hv : ∀ t : ℝ, (v 0).re ≤ 10 * (E v t).re)
    (hg : ∀ t : ℝ, (E (T (beta (q * conj u)) v) t).re ≤ Real.exp h * (E v t).re) :
    Bound u q h := by
  intro L
  rw [line, ← intervalIntegral.integral_of_le zero_le_one]
  have he := (exp_integral_le _ hs L).trans (coeff_bound _ hs h v h0 hv hg L)
  simp only [mul_sub, z_exponent, Real.exp_sub, intervalIntegral.integral_div]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr he

private lemma z_conj (L : ℕ) (t : ℝ) : z L (1-t) = conj (z L t) := by
  simp only [z, map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show (jump i : ℝ) * (1 - t) = (jump i : ℝ) + -((jump i:ℝ) * t) by ring,
    phase_add, phase_neg, show phase (jump i : ℝ) = 1 by
      simpa only [Int.cast_natCast, GBLin.ph, phase] using ph_integer (jump i : ℤ), one_mul]

theorem Bound.conjugate {u : ℂ} {q h : ℝ} (hb : Bound u q h) : Bound (conj u) q h := by
  intro L
  let f (t : ℝ) := Real.exp ((L : ℝ) * (q * (conj u * z L t).re - h))
  have hm : (∫ t in (0 : ℝ)..1, f (1-t)) ≤ 10 := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero,
      intervalIntegral.integral_of_le zero_le_one]
    exact hb L
  rw [line, ← intervalIntegral.integral_of_le zero_le_one]
  refine le_trans (le_of_eq (intervalIntegral.integral_congr ?_)) hm
  intro t _
  dsimp only [f]
  rw [z_conj, ← Complex.conj_re (conj u * conj (z L t)), map_mul, starRingEnd_self_apply, starRingEnd_self_apply]

theorem Bound.reflect {u : ℂ} {q h : ℝ} (hb : Bound u q h) : Bound (-conj u) (-q) h := by
  intro L
  simpa only [map_neg, neg_mul, Complex.neg_re, mul_neg, neg_neg] using hb.conjugate L

theorem bound_zero (u : ℂ) : Bound u 0 0 := by
  intro L
  rw [line, ← intervalIntegral.integral_of_le zero_le_one]
  norm_num

end Lin2.Pressure

end

/- TwoPressure -/
section

/-! The two integer slack inequalities imply the pointwise supersolution
hypotheses for the degree-nine binary transfer of GBLin.Pressure. -/

namespace Lin2.Pressure
open Finset GBLin.Pressure
open scoped ComplexConjugate

private theorem slackZ_le (v : ℤ → ZI) (t : ℝ) :
    (slackZ v : ℝ) ≤ (E (fun i => valZ (v i)) t).re := by
  rw [slackZ, Int.cast_sum, E, Complex.re_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j = 0
  · simp [hj, valZ, GBLin.ph]
  rw [ite_eq_right hj, Int.cast_neg, Int.cast_add, Int.cast_abs, Int.cast_abs]
  have hn : ‖GBLin.ph ((j:ℝ)*t)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hv := Complex.norm_le_abs_re_add_abs_im (valZ (v j))
  have ha := (Complex.abs_re_le_norm (valZ (v j) * GBLin.ph ((j:ℝ)*t))).trans
    ((show ‖valZ (v j) * GBLin.ph ((j:ℝ)*t)‖ = ‖valZ (v j)‖ by rw [norm_mul, hn, mul_one]).le.trans hv)
  simpa only [valZ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, add_zero, zero_add, mul_one] using (abs_le.mp ha).1

private theorem height_le (w : Row) (hh : 0 ≤ w.h) :
    (numH w.h : ℝ) ≤ (denH : ℝ) * Real.exp w.height := by
  have hn : 0 ≤ w.height := by unfold Row.height; positivity
  have hd : 0 < (denH : ℝ) := by norm_num [denH, S, Nat.factorial]
  refine le_trans (b := (denH : ℝ) * ∑ j ∈ range 7, w.height^j / (j.factorial : ℝ))
    ?_ (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hn 7) hd.le)
  apply le_of_eq
  norm_num [numH, denH, S, Row.height, Nat.factorial, sum_range_succ]
  ring

private theorem vanishes (w : Row) (i : ℤ) (hi : i ∉ Icc (-2 : ℤ) 2) :
    w.vec i = 0 := by
  rw [mem_Icc] at hi
  unfold Row.vec
  split_ifs <;> first | rfl | omega

private theorem transferZ_eq (w : Row) (u : Dir) (B : ℤ → ℂ)
    (hb : ∀ i, valZ (betaZ u w.r i) = (denZ u : ℂ) * B i) (i : ℤ) :
    valZ (transferZ (betaZ u w.r) w.vec i) =
      (denZ u : ℂ) * T B (fun j => valZ (w.vec j)) i := by
  rw [transferZ, valZ_sum, T, mul_sum]
  refine Eq.trans ?_ (sum_subset (s₁ := Icc (-2 : ℤ) 2)
    (Icc_subset_Icc (by decide : (-9:ℤ) ≤ -2) (by decide : (2:ℤ) ≤ 9)) ?_)
  · refine sum_congr rfl fun j _ => ?_
    rw [valZ_mulZ]
    split_ifs
    · rw [hb]
      ring
    · rw [valZ_zero, mul_zero, mul_zero]
  · intro j _ hj
    rw [vanishes w j hj, valZ_zero, zero_mul, mul_zero]

private theorem gapZ_eq (w : Row) (u : Dir) (B : ℤ → ℂ) (t : ℝ)
    (hb : ∀ i, valZ (betaZ u w.r i) = (denZ u : ℂ) * B i) :
    (E (fun j => valZ (w.gap u j)) t).re =
      (denZ u : ℝ) * ((numH w.h : ℝ) * (E (fun j => valZ (w.vec j)) t).re -
        (denH : ℝ) * (E (T B (fun j => valZ (w.vec j))) t).re) := by
  have he : E (fun j => valZ (w.gap u j)) t =
      (denZ u : ℂ) * ((numH w.h : ℂ) * E (fun j => valZ (w.vec j)) t -
        (denH : ℂ) * E (T B (fun j => valZ (w.vec j))) t) := by
    unfold E
    rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [Row.gap, valZ_add, valZ_smZ, valZ_smZ, Int.cast_mul, Int.cast_neg,
      transferZ_eq w u B hb]
    ring
  rw [he]
  simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.sub_re, zero_mul, sub_zero]


theorem Row.bound {u : Dir} {w : Row} (hw : w.ok u = true) :
    Bound u.val w.q w.height := by
  rw [Row.ok, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨hu,hr,hh,hv,hg⟩ := hw
  have hl : 0 < u.l := (of_decide_eq_true hu).1
  have hn : ‖(w.r : ℂ) / 100 * conj u.val‖ = |(w.r : ℝ)| / 100 := by
    rw [norm_mul, Complex.norm_conj, Dir.norm_val hu, mul_one, norm_div, Complex.norm_intCast]
    norm_num
  have hq : (w.q : ℂ) = (w.r : ℂ) / 100 := by simp [Row.q]
  have hs : ‖(w.q : ℂ) * conj u.val‖ ≤ 4/3 := by
    rw [hq, hn]
    have ha : |(w.r : ℝ)| ≤ 133 := by exact_mod_cast hr
    linarith only [ha]
  let v (j : ℤ) := valZ (w.vec j)
  have hv0 : (v 0).re = (S : ℝ) := by simp [v, vec, valZ]
  have hvp : 0 < (v 0).re := by rw [hv0]; norm_num [S]
  have hlower (t : ℝ) : (v 0).re ≤ 10 * (E v t).re := by
    rw [hv0]
    exact (show (S : ℝ) ≤ 10 * (slackZ w.vec : ℝ) by exact_mod_cast hv).trans
      (mul_le_mul_of_nonneg_left (slackZ_le w.vec t) (by norm_num))
  refine bound_of_supersolution hs v hvp hlower (fun t => ?_)
  have ha := (show (0:ℝ) ≤ (slackZ (w.gap u) : ℝ) by exact_mod_cast hg).trans
    (slackZ_le (w.gap u) t)
  rw [gapZ_eq w u _ t (betaZ_eq u w.r hl hn)] at ha
  have hZ : 0 < (denZ u : ℝ) := by
    have hlr : 0 < (u.l : ℝ) := by exact_mod_cast hl
    unfold denZ
    push_cast
    positivity
  have hH : 0 < (denH : ℝ) := by norm_num [denH, S, Nat.factorial]
  have hvn : 0 ≤ (E v t).re := by linarith only [hlower t, hvp]
  rw [hq]
  apply le_of_mul_le_mul_left _ hH
  rw [← mul_assoc]
  exact (sub_nonneg.mp (nonneg_of_mul_nonneg_right ha hZ)).trans
    (mul_le_mul_of_nonneg_right (height_le w hh) hvn)

end Lin2.Pressure

end
