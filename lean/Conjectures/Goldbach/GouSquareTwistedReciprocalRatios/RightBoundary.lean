import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Basic

noncomputable section

open Complex Real MeasureTheory GoldbachSquareRatios

namespace GouSquare

theorem same_squarefree_parts {k l n m : ℕ} (hk : 0 < k)
    (hn : Squarefree n) (hm : Squarefree m) (h : k ^ 2 * n = l ^ 2 * m) :
    n = m ∧ k = l := by
  have hnm : (n : ℤ) = (m : ℤ) := by
    apply Rat.sq_mul_squarefree_unique (by simpa using hn) (by simpa using hm)
      (k : ℚ) (l : ℚ) (by positivity)
    exact_mod_cast h
  have e : n = m := by exact_mod_cast hnm
  refine ⟨e, ?_⟩
  subst m
  have hkl : k^2 = l^2 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn.ne_zero) h
  exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hkl

theorem square_resonance {k l n m : ℕ} (hk : 0 < k) (hkl : k ≠ l)
    (h : k ^ 2 * n = l ^ 2 * m) :
    ArithmeticFunction.moebius n * ArithmeticFunction.moebius m = 0 := by
  by_cases hn : Squarefree n
  · by_cases hm : Squarefree m
    · exact (hkl (same_squarefree_parts hk hn hm h).2).elim
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hm]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]

private theorem log_gap_of_lt {a b : ℕ} (hb : 0 < b) (h : b < a) :
    1 ≤ (a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) := by
  have ha : 0 < a := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hrr : 0 < (a : ℝ) / (b : ℝ) := div_pos haR hbR
  have hr := Real.one_sub_inv_le_log_of_pos hrr
  rw [inv_div] at hr
  have hra : (0 : ℝ) < a := by positivity
  have hab : (b : ℝ) + (1 : ℝ) ≤ a := by exact_mod_cast (show b + 1 ≤ a from h)
  have hmul := mul_le_mul_of_nonneg_left hr hra.le
  have heq : (a : ℝ) * (1 - (b : ℝ) / a) = a-b := by field_simp
  linarith

theorem log_separation {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    1 ≤ (max a b : ℝ) * |Real.log (a : ℝ) - Real.log (b : ℝ)| := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [max_eq_right (show (a : ℝ) ≤ b by exact_mod_cast h.le), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast h.le)))]
    rw [← Real.log_div (by positivity) (by positivity)]
    exact log_gap_of_lt ha h
  · rw [max_eq_left (show (b : ℝ) ≤ a by exact_mod_cast h.le), abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast h.le)))]
    rw [← Real.log_div (by positivity) (by positivity)]
    exact log_gap_of_lt hb h

theorem oscillating_integral {a b : ℕ} (U : ℝ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    ‖∫ t in (0 : ℝ)..U, Complex.exp ((Complex.I *
      ((Real.log (a : ℝ) - Real.log (b : ℝ) : ℝ) : ℂ)) * (t : ℂ))‖ ≤ 2 * (max a b : ℝ) := by
  let w := Real.log (a : ℝ) - Real.log (b : ℝ)
  have sep : 1 ≤ (max a b : ℝ) * |w| := log_separation ha hb hne
  have w0 : w ≠ 0 := by intro hw; simp [hw] at sep; linarith
  have iw : Complex.I * (w : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast w0)
  change ‖∫ t in (0 : ℝ)..U, Complex.exp ((Complex.I * (w : ℂ)) * t)‖ ≤ _
  rw [integral_exp_mul_complex iw, norm_div]
  have r : ‖Complex.I * (w : ℂ)‖ = |w| := by simp
  rw [r, div_le_iff₀ (abs_pos.mpr w0)]
  have unit : ‖Complex.exp ((Complex.I * (w : ℂ)) * (U : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have ub := norm_sub_le (Complex.exp ((Complex.I * (w : ℂ)) * (U : ℂ)))
    (Complex.exp ((Complex.I * (w : ℂ)) * ((0 : ℝ) : ℂ)))
  simp [unit] at ub
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  nlinarith


def weight (n : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (-(s * ((Real.log ((n+1 : ℕ) : ℝ) : ℝ) : ℂ)))

def coeff (n : ℕ) (s : ℂ) : ℂ := (ArithmeticFunction.moebius (n+1) : ℂ) * weight n s

theorem weight_eq_inv (n : ℕ) (s : ℂ) : weight n s = (((n+1 : ℕ) : ℂ) ^ s)⁻¹ := by
  have nz : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Complex.cpow_def_of_ne_zero nz, ← Complex.exp_neg, weight, ← Complex.natCast_log]
  congr 2
  ring

theorem weight_add (n : ℕ) (s t : ℂ) : weight n s * weight n t = weight n (s+t) := by
  unfold weight
  rw [← Complex.exp_add]
  congr 1
  ring

theorem weight_norm (n : ℕ) (s : ℂ) : ‖weight n s‖ = 1 / ((n+1 : ℕ) : ℝ) ^ s.re := by
  rw [weight_eq_inv, norm_inv, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), one_div]

theorem hasSum_weight {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => weight n s) (riemannZeta s) := by
  have h := LSeriesHasSum_one hs
  change HasSum (LSeries.term 1 s) (riemannZeta s) at h
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.range_one, Finset.sum_singleton, LSeries.term_zero, sub_zero] at h
  exact h.congr_fun fun n => by simp [weight_eq_inv]

theorem hasSum_coeff {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => coeff n s) (invZeta s) := by
  have h := (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  have hm := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at hm
  rw [mul_comm] at hm
  have he := eq_inv_of_mul_eq_one_left hm
  have hs1 : s ≠ 1 := by intro hh; simp [hh] at hs
  rw [invZeta, ite_eq_right hs1, ← he]
  change HasSum (LSeries.term _ s) _ at h
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.range_one, Finset.sum_singleton, LSeries.term_zero, sub_zero] at h
  exact h.congr_fun fun n => by
    simp [coeff, weight_eq_inv, div_eq_mul_inv]


private abbrev SquareIndices := {d : ℕ // Squarefree (d+1)}

private def sqIndex (p : ℕ × SquareIndices) : ℕ := (p.1+1)^2*(p.2.1+1)-1

private theorem sqIndex_spec (p : ℕ × SquareIndices) :
    sqIndex p + 1 = (p.1+1)^2*(p.2.1+1) := by
  unfold sqIndex
  have hh : 0 < (p.1+1)^2*(p.2.1+1) := by positivity
  omega

private def squareEquiv : (ℕ × SquareIndices) ≃ ℕ :=
  Equiv.ofBijective sqIndex (by
    constructor
    · rintro ⟨i,d⟩ ⟨j,e⟩ hh
      have hh' := congrArg (·+1) hh
      rw [sqIndex_spec, sqIndex_spec] at hh'
      obtain ⟨hd, hi⟩ := same_squarefree_parts (Nat.succ_pos i) d.prop e.prop hh'
      simp only at hd hi
      have de : d.val = e.val := by omega
      have ij : i = j := by omega
      exact Prod.ext ij (Subtype.ext de)
    · intro n
      obtain ⟨d,i,hdi,hd⟩ := Nat.sq_mul_squarefree_of_pos' (Nat.succ_pos n)
      exact ⟨(i, ⟨d, hd⟩), by simp [sqIndex, hdi]⟩)

private theorem decomposed_weight (p : ℕ × SquareIndices) (s : ℂ) :
    weight (squareEquiv p) s = weight p.1 (2*s) * weight p.2.1 s := by
  change weight (sqIndex p) s = _
  unfold weight
  rw [sqIndex_spec, Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem hasSum_moebius_square {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (ArithmeticFunction.moebius (n+1) : ℂ)^2 * weight n s)
      (riemannZeta s / riemannZeta (2*s)) := by
  classical
  have hs2 : 1 < (2*s).re := by simp [Complex.mul_re]; linarith
  have h := hasSum_weight hs
  have h2 := hasSum_weight hs2
  have hsf := h.summable.subtype (fun n => Squarefree (n+1))
  let sfTotal := ∑' d : SquareIndices, weight d.1 s
  have hz : riemannZeta (2*s) * sfTotal = riemannZeta s := by
    calc
      _ = ∑' p : ℕ × SquareIndices, weight p.1 (2*s) * weight p.2.1 s := by
        rw [← h2.tsum_eq]
        exact tsum_mul_tsum_of_summable_norm h2.summable.norm hsf.norm
      _ = ∑' p : ℕ × SquareIndices, weight (squareEquiv p) s :=
        tsum_congr fun p => (decomposed_weight p s).symm
      _ = riemannZeta s := (squareEquiv.tsum_eq (fun n : ℕ => weight n s)).trans h.tsum_eq
  have ht : sfTotal = riemannZeta s / riemannZeta (2*s) :=
    (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs2)).2 (by rw [mul_comm, hz])
  rw [← ht]
  have hsf' := (hasSum_subtype_iff_indicator
    (s := {n : ℕ | Squarefree (n+1)}) (f := fun n => weight n s)
    (a := sfTotal)).mp hsf.hasSum
  refine hsf'.congr_fun fun n => ?_
  by_cases hn : Squarefree (n+1)
  · have hh : (ArithmeticFunction.moebius (n+1) : ℂ)^2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hn
    rw [hh, one_mul]
    simp [Set.indicator, hn]
  · simp [Set.indicator, hn, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]


def freq (k n : ℕ) : ℕ := k^2*(n+1)

def osc (A B : ℕ) (x : ℝ) : ℂ :=
  Complex.exp ((Complex.I * ((Real.log (A:ℝ) - Real.log (B:ℝ) : ℝ) : ℂ)) * (x:ℂ))

def pairCoeff (a b : ℝ) (z : ℂ) (p : ℕ × ℕ) : ℂ :=
  coeff p.1 (argument z a) * coeff p.2 (argument z b)

def pairTerm (k l : ℕ) (a b : ℝ) (z : ℂ) (p : ℕ × ℕ) (x : ℝ) : ℂ :=
  pairCoeff a b z p * osc (freq l p.2) (freq k p.1) x

def powerWeight (d n : ℕ) : ℝ := 1 / ((n+1 : ℕ) : ℝ)^d

def pairBound (d : ℕ) (p : ℕ × ℕ) : ℝ := powerWeight d p.1 * powerWeight d p.2

theorem freq_pos (k n : ℕ) (hk : 0 < k) : 0 < freq k n := by unfold freq; positivity

private theorem log_freq (k n : ℕ) (hk : 0 < k) :
    Real.log (freq k n : ℝ) = 2 * Real.log (k : ℝ) + Real.log ((n+1 : ℕ) : ℝ) := by
  unfold freq
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  norm_num

private theorem phase_eq (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (x : ℝ) :
    phase k l x = Complex.exp (((Real.log (l:ℝ) - Real.log (k:ℝ) : ℝ):ℂ) * (2*Complex.I*(x:ℂ))) := by
  have ek : (k:ℝ) ≠ 0 := by positivity
  have el : (l:ℝ) ≠ 0 := by positivity
  have en : ((l : ℂ) / (k : ℂ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hl.ne') (Nat.cast_ne_zero.mpr hk.ne')
  rw [phase, Complex.cpow_def_of_ne_zero en, ← Complex.ofReal_natCast l,
    ← Complex.ofReal_natCast k, ← Complex.ofReal_div, ← Complex.ofReal_log (by positivity),
    Real.log_div el ek]

theorem term_eq (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (a b x : ℝ) (z : ℂ) (p : ℕ × ℕ) :
    phase k l x * (coeff p.1 (argument z (a+x)) * coeff p.2 (argument z (b-x))) =
      pairTerm k l a b z p x := by
  have hw : phase k l x * (weight p.1 (argument z (a+x)) * weight p.2 (argument z (b-x))) =
      (weight p.1 (argument z a) * weight p.2 (argument z b)) * osc (freq l p.2) (freq k p.1) x := by
    rw [phase_eq k l hk hl]
    unfold weight osc argument
    rw [log_freq l p.2 hl, log_freq k p.1 hk]
    simp only [← Complex.exp_add]
    push_cast
    congr 1
    ring
  calc
    _ = ((ArithmeticFunction.moebius (p.1+1):ℂ) * (ArithmeticFunction.moebius (p.2+1):ℂ)) *
        (phase k l x * (weight p.1 (argument z (a+x)) * weight p.2 (argument z (b-x)))) := by
      unfold coeff
      ring
    _ = _ := by rw [hw]; unfold pairTerm pairCoeff coeff; ring

theorem summable_powerWeight {d : ℕ} (hd : 1 < d) : Summable (powerWeight d) :=
  (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr hd)

theorem powerWeight_nonneg (d n : ℕ) : 0 ≤ powerWeight d n := by unfold powerWeight; positivity

theorem summable_pairBound {d : ℕ} (hd : 1 < d) : Summable (pairBound d) :=
  (summable_powerWeight hd).mul_of_nonneg (summable_powerWeight hd) (powerWeight_nonneg d)
    (powerWeight_nonneg d)

theorem coeff_norm {s : ℂ} (hs : s.re = 3) (n : ℕ) : ‖coeff n s‖ ≤ powerWeight 3 n := by
  have hm : ‖(ArithmeticFunction.moebius (n+1):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n+1)
  rw [coeff, norm_mul, weight_norm, hs]
  have e : ((n+1 : ℕ):ℝ) ^ (3:ℝ) = ((n+1 : ℕ):ℝ)^3 := by norm_num
  rw [e]
  simpa only [one_mul, powerWeight] using
    mul_le_mul_of_nonneg_right hm (powerWeight_nonneg 3 n)

theorem right_arg (z : ℂ) (hz : z.re = 5/2) (a : ℝ) : (argument z a).re = 3 := by
  rw [argument_re, hz]; norm_num

theorem pairCoeff_norm (a b : ℝ) (z : ℂ) (hz : z.re = 5/2) (p : ℕ × ℕ) :
    ‖pairCoeff a b z p‖ ≤ pairBound 3 p := by
  rw [pairCoeff, norm_mul]
  exact mul_le_mul (coeff_norm (right_arg z hz a) _) (coeff_norm (right_arg z hz b) _)
    (norm_nonneg _) (powerWeight_nonneg ..)

theorem norm_osc (A B : ℕ) (x : ℝ) : ‖osc A B x‖ = 1 := by
  let w := Real.log (A:ℝ) - Real.log (B:ℝ)
  change ‖Complex.exp ((Complex.I * (w:ℂ)) * (x:ℂ))‖ = 1
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

set_option maxHeartbeats 1000000 in
theorem hasSum_pairTerm (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (a b : ℝ)
    (z : ℂ) (hz : z.re = 5/2) (x : ℝ) :
    HasSum (fun p : ℕ × ℕ => pairTerm k l a b z p x) (integrand k l a b z x) := by
  have h₁ := hasSum_coeff (s := argument z (a+x)) (by rw [right_arg z hz]; norm_num)
  have h₂ := hasSum_coeff (s := argument z (b-x)) (by rw [right_arg z hz]; norm_num)
  have hprod := h₁.mul h₂ (summable_mul_of_summable_norm (f := fun n => coeff n (argument z (a+x)))
    (g := fun n => coeff n (argument z (b-x))) h₁.summable.norm h₂.summable.norm)
  have h := hprod.mul_left (phase k l x)
  rw [integrand, mul_assoc]
  exact h.congr_fun fun p => (term_eq k l hk hl a b x z p).symm

theorem hasSum_integral_pair (U : ℝ) (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (a b : ℝ)
    (z : ℂ) (hz : z.re = 5/2) :
    HasSum (fun p : ℕ × ℕ => ∫ x in (0:ℝ)..U, pairTerm k l a b z p x)
      (∫ x in (0:ℝ)..U, integrand k l a b z x) := by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun p _ => pairBound 3 p)
  · intro p
    apply Continuous.aestronglyMeasurable
    unfold pairTerm osc
    fun_prop
  · intro p
    exact Filter.Eventually.of_forall fun x _ => by
      simpa only [pairTerm, norm_mul, norm_osc, mul_one] using pairCoeff_norm a b z hz p
  · exact Filter.Eventually.of_forall fun _ _ => summable_pairBound (by decide)
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun x _ => hasSum_pairTerm k l hk hl a b z hz x


def diagTerm (U : ℝ) (k l : ℕ) (a b : ℝ) (z : ℂ) (p : ℕ × ℕ) : ℂ :=
  if k=l ∧ p.1=p.2 then (U:ℂ) * pairCoeff a b z p else 0

private theorem pairCoeff_zero_of_resonance (k l : ℕ) (hk : 0 < k) (a b : ℝ) (z : ℂ)
    (p : ℕ × ℕ) (hkl : k ≠ l) (hh : freq l p.2 = freq k p.1) : pairCoeff a b z p = 0 := by
  have h := square_resonance (k := k) (l := l) (n := p.1+1) (m := p.2+1) hk hkl hh.symm
  have hc : (ArithmeticFunction.moebius (p.1+1):ℂ) * (ArithmeticFunction.moebius (p.2+1):ℂ) = 0 := by
    exact_mod_cast h
  unfold pairCoeff coeff
  rw [mul_mul_mul_comm, hc, zero_mul]

private theorem resonance_integral (U : ℝ) (k l : ℕ) (hk : 0 < k) (a b : ℝ) (z : ℂ)
    (p : ℕ × ℕ) (hh : freq l p.2 = freq k p.1) :
    (∫ x in (0:ℝ)..U, pairTerm k l a b z p x) = diagTerm U k l a b z p := by
  by_cases hkl : k = l
  · subst l
    have hnm := Nat.eq_of_mul_eq_mul_left (pow_pos hk 2) (show k^2 * (p.1+1) = k^2*(p.2+1) from hh.symm)
    have e : p.1 = p.2 := by omega
    simp [pairTerm, osc, hh, diagTerm, e, intervalIntegral.integral_const, Complex.real_smul]
  · simp [pairTerm, pairCoeff_zero_of_resonance k l hk a b z p hkl hh, diagTerm, hkl]

theorem pairBound_nonneg (d : ℕ) (p : ℕ × ℕ) : 0 ≤ pairBound d p :=
  mul_nonneg (powerWeight_nonneg d _) (powerWeight_nonneg d _)

private theorem bound_weight_cancel (k l : ℕ) (p : ℕ × ℕ) :
    pairBound 3 p * (2 * ((freq l p.2 : ℝ) * (freq k p.1 : ℝ))) =
      (2*((k:ℝ)*l)^2) * pairBound 2 p := by
  unfold freq pairBound powerWeight
  push_cast
  field_simp

theorem pair_error_le (U : ℝ) (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (a b : ℝ)
    (z : ℂ) (hz : z.re = 5/2) (p : ℕ × ℕ) :
    ‖(∫ x in (0:ℝ)..U, pairTerm k l a b z p x) - diagTerm U k l a b z p‖ ≤
      (2*((k:ℝ)*l)^2) * pairBound 2 p := by
  by_cases hh : freq l p.2 = freq k p.1
  · rw [resonance_integral U k l hk a b z p hh, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (pairBound_nonneg ..)
  have hd : ¬(k=l ∧ p.1=p.2) := by
    rintro ⟨hkl, hnm⟩
    exact hh (by rw [hkl, hnm])
  rw [diagTerm, ite_eq_right hd, sub_zero]
  change ‖∫ x in (0:ℝ)..U, pairCoeff a b z p * osc (freq l p.2) (freq k p.1) x‖ ≤ _
  rw [intervalIntegral.integral_const_mul, norm_mul]
  have he := oscillating_integral U (freq_pos l p.2 hl) (freq_pos k p.1 hk) hh
  have hA : 1 ≤ (freq l p.2 : ℝ) := by exact_mod_cast (freq_pos l p.2 hl)
  have hB : 1 ≤ (freq k p.1 : ℝ) := by exact_mod_cast (freq_pos k p.1 hk)
  have hmax : max (freq l p.2 : ℝ) (freq k p.1 : ℝ) ≤ (freq l p.2 : ℝ) * (freq k p.1 : ℝ) :=
    max_le (le_mul_of_one_le_right (by positivity) hB) (le_mul_of_one_le_left (by positivity) hA)
  calc
    _ ≤ pairBound 3 p * (2 * max (freq l p.2 : ℝ) (freq k p.1 : ℝ)) :=
      mul_le_mul (pairCoeff_norm a b z hz p) he (norm_nonneg _) (pairBound_nonneg ..)
    _ ≤ pairBound 3 p * (2 * ((freq l p.2 : ℝ) * (freq k p.1 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax (by norm_num)) (pairBound_nonneg ..)
    _ = _ := bound_weight_cancel k l p


private theorem hasSum_diag (U : ℝ) (k l : ℕ) (a b : ℝ) (z : ℂ) (hz : z.re = 5/2) :
    HasSum (diagTerm U k l a b z)
      (if k = l then (U : ℂ) * diagonal (center a b z) else 0) := by
  classical
  by_cases hkl : k = l
  · subst l
    simp only [ite_true, eq_self]
    have hs : 1 < (1+center a b z).re := by
      simp only [Complex.add_re, Complex.one_re, center_re, hz]
      norm_num
    have h := (hasSum_moebius_square hs).mul_left (U:ℂ)
    have he : 2*(1+center a b z) = 2 + 2*center a b z := by ring
    rw [he] at h
    have hsum : argument z a + argument z b = 1 + center a b z := by
      unfold argument center
      push_cast
      ring
    have hc (n : ℕ) : pairCoeff a b z (n,n) =
        (ArithmeticFunction.moebius (n+1):ℂ)^2 * weight n (1+center a b z) := by
      change ((_ * weight n (argument z a)) * (_ * weight n (argument z b))) = _
      rw [mul_mul_mul_comm, ← pow_two, weight_add, hsum]
    let g : ℕ → ℕ × ℕ := fun n => (n,n)
    have hi : Function.Injective g := fun i j eq => congrArg Prod.fst eq
    have hvan : ∀ p : ℕ × ℕ, p ∉ Set.range g → diagTerm U k k a b z p = 0 := by
      rintro ⟨i,j⟩ hout
      have hne : i ≠ j := by rintro rfl; apply hout; exact ⟨i,rfl⟩
      simp [diagTerm, hne]
    apply (hi.hasSum_iff hvan).1
    apply h.congr_fun
    intro n
    change diagTerm U k k a b z (n,n) = _
    simp [diagTerm, hc]
  · rw [ite_eq_right hkl]
    exact (hasSum_zero (β := ℕ × ℕ) (α := ℂ)).congr_fun fun p => by simp [diagTerm, hkl]

theorem right_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : ℝ) (k l : ℕ), 0 < k → 0 < l → ∀ (a b : ℝ) (z : ℂ),
      z.re = 5/2 → ‖integralError U k l a b z‖ ≤ C * ((k:ℝ)*l)^2 := by
  let M := ∑' p : ℕ × ℕ, pairBound 2 p
  have hM : 0 ≤ M := tsum_nonneg (pairBound_nonneg 2)
  refine ⟨2*M+1, by linarith, ?_⟩
  intro U k l hk hl a b z hz
  have he := (hasSum_integral_pair U k l hk hl a b z hz).sub (hasSum_diag U k l a b z hz)
  let v (p : ℕ × ℕ) := (∫ x in (0:ℝ)..U, pairTerm k l a b z p x) - diagTerm U k l a b z p
  change HasSum v (integralError U k l a b z) at he
  have hsum := summable_pairBound (d := 2) (by decide)
  rw [← he.tsum_eq]
  calc
    _ ≤ ∑' p, ‖v p‖ := norm_tsum_le_tsum_norm he.summable.norm
    _ ≤ ∑' p, (2*((k:ℝ)*l)^2) * pairBound 2 p := he.summable.norm.tsum_le_tsum
      (fun p => pair_error_le U k l hk hl a b z hz p) (hsum.mul_left _)
    _ = (2*((k:ℝ)*l)^2) * M := hsum.tsum_mul_left _
    _ ≤ (2*M+1) * ((k:ℝ)*l)^2 := by nlinarith [sq_nonneg ((k:ℝ)*l)]

end GouSquare
