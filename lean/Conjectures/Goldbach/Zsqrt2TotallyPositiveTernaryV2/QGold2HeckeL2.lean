import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.Zsqrt2TotallyPositiveTernaryV2.QGold2Arithmetic
import Conjectures.Goldbach.Zsqrt2TotallyPositiveTernaryV2.QGold2Lattice
import Conjectures.Goldbach.Zsqrt2TotallyPositiveTernaryV2.QGold2Characters
import Conjectures.Goldbach.Zsqrt2TotallyPositiveTernaryV2.QGold2HeckeL1

/- Adapted for ℤ[√2] from AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5HeckeL2
   by zc635, goldbach-proofs commit af7eef370. -/
namespace QGold2Mitsui

open scoped BigOperators Classical ComplexConjugate
open Finset Complex Filter Topology Set MeasureTheory

noncomputable section

/-!
### Section 1: Hecke Grössencharakter Dirichlet Series, Convolutions, and 3-4-1 Inequality
-/

/-- Dirichlet series coefficient `a_{χ,m}(n) = ∑_{N(z)=n, z primary} psiChar χ m z`. -/
def qDirCoeff {d : QGold} (χ : QChar d) (m : ℤ) (n : ℕ) : ℂ :=
  ∑ z ∈ qPrimaryNormSet n, psiChar χ m z

/-- Möbius-twisted coefficient `∑_{N(z)=n, z primary} qMu z * psiChar χ m z`. -/
def qMuCoeff {d : QGold} (χ : QChar d) (m : ℤ) (n : ℕ) : ℂ :=
  ∑ z ∈ qPrimaryNormSet n, (qMu z : ℂ) * psiChar χ m z

/-- von Mangoldt-twisted coefficient `∑_{N(z)=n, z primary} qLambda z * psiChar χ m z`. -/
def qPrimeCoeff {d : QGold} (χ : QChar d) (m : ℤ) (n : ℕ) : ℂ :=
  ∑ z ∈ qPrimaryNormSet n, (qLambda z : ℂ) * psiChar χ m z

/-- Logarithmic Hecke coefficient `qPrimeCoeff χ m n / log n`. -/
def qLogCoeff {d : QGold} (χ : QChar d) (m : ℤ) (n : ℕ) : ℂ :=
  if n ≤ 1 then 0 else qPrimeCoeff χ m n / (Real.log (n : ℝ) : ℂ)

lemma qDirCoeff_zero {d : QGold} (χ : QChar d) (m : ℤ) : qDirCoeff χ m 0 = 0 := by
  simp [qDirCoeff, qPrimaryNormSet_zero]

lemma qDirCoeff_one {d : QGold} (χ : QChar d) (m : ℤ) : qDirCoeff χ m 1 = 1 := by
  simp [qDirCoeff, qPrimaryNormSet_one, psiChar_one]

lemma qMuCoeff_zero {d : QGold} (χ : QChar d) (m : ℤ) : qMuCoeff χ m 0 = 0 := by
  simp [qMuCoeff, qPrimaryNormSet_zero]

lemma qPrimeCoeff_zero {d : QGold} (χ : QChar d) (m : ℤ) : qPrimeCoeff χ m 0 = 0 := by
  simp [qPrimeCoeff, qPrimaryNormSet_zero]

lemma qPrimeCoeff_one {d : QGold} (χ : QChar d) (m : ℤ) : qPrimeCoeff χ m 1 = 0 := by
  simp [qPrimeCoeff, qPrimaryNormSet_one]
  suffices qLambda 1 = 0 by simp [this]
  unfold qLambda
  rw [dite_eq_right]
  rintro ⟨p, j, _, hp, hj, hass⟩
  have h4 := two_le_qnorm_of_prime hp
  have h1 : qnorm p ^ j = 1 := by rw [← qnorm_pow, qnorm_eq_of_associated hass, qnorm_one]
  have hge4 : 2 ≤ qnorm p ^ j := le_trans h4 (Nat.le_self_pow (by omega) _)
  omega

lemma qLogCoeff_zero {d : QGold} (χ : QChar d) (m : ℤ) : qLogCoeff χ m 0 = 0 := by
  simp [qLogCoeff]

lemma qLogCoeff_one {d : QGold} (χ : QChar d) (m : ℤ) : qLogCoeff χ m 1 = 0 := by
  simp [qLogCoeff]

lemma qDirCoeff_one_zero_modOne (n : ℕ) :
    qDirCoeff (1 : QChar 1) 0 n = (qRepCount n : ℂ) := by
  unfold qDirCoeff qRepCount
  have h1 : ∀ z ∈ qPrimaryNormSet n, psiChar (1 : QChar 1) 0 z = 1 := by
    intro z hz
    rw [psiChar_one_zero one_ne_zero (mem_qPrimaryNormSet.mp hz).1.isTP]
    exact ite_eq_left isCoprime_one_right
  rw [Finset.sum_congr rfl h1]
  simp

lemma norm_qDirCoeff_le {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) (n : ℕ) :
    ‖qDirCoeff χ m n‖ ≤ (qRepCount n : ℝ) := by
  unfold qDirCoeff qRepCount
  calc ‖∑ z ∈ qPrimaryNormSet n, psiChar χ m z‖
      ≤ ∑ z ∈ qPrimaryNormSet n, ‖psiChar χ m z‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ qPrimaryNormSet n, (1 : ℝ) :=
        Finset.sum_le_sum fun z _ => norm_psiChar_le_one hd χ m z
    _ = ((qPrimaryNormSet n).card : ℝ) := by simp

lemma norm_qMuCoeff_le {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) (n : ℕ) :
    ‖qMuCoeff χ m n‖ ≤ (qRepCount n : ℝ) := by
  unfold qMuCoeff qRepCount
  calc ‖∑ z ∈ qPrimaryNormSet n, (qMu z : ℂ) * psiChar χ m z‖
      ≤ ∑ z ∈ qPrimaryNormSet n, ‖(qMu z : ℂ) * psiChar χ m z‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ qPrimaryNormSet n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [norm_mul, Complex.norm_intCast]
        have hmu : |(qMu z : ℝ)| ≤ 1 := by exact_mod_cast qMu_abs_le_one z
        have hc := norm_psiChar_le_one hd χ m z
        calc |(qMu z : ℝ)| * ‖psiChar χ m z‖ ≤ 1 * 1 :=
              mul_le_mul hmu hc (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = ((qPrimaryNormSet n).card : ℝ) := by simp

lemma norm_qPrimeCoeff_le {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) (n : ℕ) :
    ‖qPrimeCoeff χ m n‖ ≤ 2 * Real.log (n : ℝ) := by
  by_cases hn1 : n ≤ 1
  · have h0 : qPrimeCoeff χ m n = 0 := by
      interval_cases n
      · exact qPrimeCoeff_zero χ m
      · exact qPrimeCoeff_one χ m
    rw [h0, norm_zero]
    have hlog : 0 ≤ Real.log (n : ℝ) := by interval_cases n <;> simp
    linarith only [hlog]
  unfold qPrimeCoeff
  have hsum_re : ∑ z ∈ qPrimaryNormSet n, qLambda z =
      (1 + (chi8 (n : ZMod 8)).re) * ArithmeticFunction.vonMangoldt n := by
    have hc := congrArg Complex.re (sum_qPrimaryNormSet_qLambda_eq n)
    rw [← Complex.ofReal_sum, Complex.ofReal_re] at hc
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.add_re, Complex.one_re]
  have hchi_le : (chi8 (n : ZMod 8)).re ≤ 1 := by
    rw [chi8_apply_nat]
    split_ifs <;> norm_num
  have hlam_le : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  have hlam_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  calc ‖∑ z ∈ qPrimaryNormSet n, (qLambda z : ℂ) * psiChar χ m z‖
      ≤ ∑ z ∈ qPrimaryNormSet n, ‖(qLambda z : ℂ) * psiChar χ m z‖ := norm_sum_le _ _
    _ ≤ ∑ z ∈ qPrimaryNormSet n, qLambda z := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (qLambda_nonneg z)]
        exact mul_le_of_le_one_right (qLambda_nonneg z) (norm_psiChar_le_one hd χ m z)
    _ = (1 + (chi8 (n : ZMod 8)).re) * ArithmeticFunction.vonMangoldt n := hsum_re
    _ ≤ 2 * Real.log (n : ℝ) := by
        have h1 : 1 + (chi8 (n : ZMod 8)).re ≤ 2 := by linarith only [hchi_le]
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        calc (1 + (chi8 (n : ZMod 8)).re) * ArithmeticFunction.vonMangoldt n
            ≤ 2 * ArithmeticFunction.vonMangoldt n := mul_le_mul_of_nonneg_right h1 hlam_nn
          _ ≤ 2 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hlam_le (by norm_num)

lemma norm_qLogCoeff_le {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) (n : ℕ) :
    ‖qLogCoeff χ m n‖ ≤ 2 := by
  unfold qLogCoeff
  split_ifs with h
  · norm_num
  · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog, div_le_iff₀ hlog]
    exact norm_qPrimeCoeff_le hd χ m n

lemma LSeriesSummable_qDirCoeff {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (qDirCoeff χ m) s := by
  refine (LSeriesSummable_qRepCount hs).norm.of_norm_bounded fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_qDirCoeff_le hd χ m n) (norm_nonneg _)

lemma LSeriesSummable_qMuCoeff {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (qMuCoeff χ m) s := by
  refine (LSeriesSummable_qRepCount hs).norm.of_norm_bounded fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_qMuCoeff_le hd χ m n) (norm_nonneg _)

lemma LSeriesSummable_qLogCoeff {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (qLogCoeff χ m) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 2) (fun n _ => norm_qLogCoeff_le hd χ m n) hs

lemma LSeriesSummable_qPrimeCoeff {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (qPrimeCoeff χ m) s := by
  have habs : LSeries.abscissaOfAbsConv (qLogCoeff χ m) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun _ hz =>
      LSeriesSummable_qLogCoeff hd χ m hz)
  have hlog := LSeriesSummable_logMul_of_lt_re (f := qLogCoeff χ m)
    (lt_of_le_of_lt habs (by exact_mod_cast hs))
  refine (LSeriesSummable_congr s fun {n} _ => ?_).2 hlog
  simp only [LSeries.logMul, qLogCoeff]
  by_cases h1 : n = 1
  · subst h1; simp [qPrimeCoeff_one]
  · have hgt : ¬ n ≤ 1 := by omega
    rw [ite_eq_right hgt]
    have hlogne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hclog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [hclog]
    field_simp [hlogne]

lemma abscissaOfAbsConv_qDirCoeff_le_one {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) :
    LSeries.abscissaOfAbsConv (qDirCoeff χ m) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun _ hs =>
    LSeriesSummable_qDirCoeff hd χ m hs)

lemma abscissaOfAbsConv_qLogCoeff_le_one {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) :
    LSeries.abscissaOfAbsConv (qLogCoeff χ m) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun _ hs =>
    LSeriesSummable_qLogCoeff hd χ m hs)

lemma cofactor_mem_qDivisors {z e : QGold} (hz : z ≠ 0) (he : e ∈ qDivisors z) :
    toPrimary (z / e) ∈ qDivisors z := by
  rcases (mem_qDivisors hz).mp he with ⟨hep, hed⟩
  have hmul : e * (z / e) = z := EuclideanDomain.mul_div_cancel' hep.ne_zero hed
  have hq0 : z / e ≠ 0 := fun h0 => hz (by rw [← hmul, h0, mul_zero])
  refine (mem_qDivisors hz).mpr ⟨toPrimary_isPrimary hq0, ?_⟩
  rw [(toPrimary_associated _).dvd_iff_dvd_left]
  exact ⟨e, by rw [mul_comm, hmul]⟩

lemma toPrimary_mul_cofactor {z e : QGold} (hz : z ≠ 0) (he : e ∈ qDivisors z) :
    toPrimary (e * toPrimary (z / e)) = toPrimary z := by
  rcases (mem_qDivisors hz).mp he with ⟨hep, hed⟩
  have hmul : e * (z / e) = z := EuclideanDomain.mul_div_cancel' hep.ne_zero hed
  rw [toPrimary_eq_iff_associated]
  have h1 : Associated (e * toPrimary (z / e)) (e * (z / e)) :=
    (Associated.refl e).mul_mul (toPrimary_associated (z / e))
  rwa [hmul] at h1

/-- Universal Dirichlet convolution identity on `qPrimaryNormSet` via primary divisors. -/
lemma qPrimaryNormSet_conv (f g : QGold → ℂ) (n : ℕ) :
    LSeries.convolution (fun k => ∑ x ∈ qPrimaryNormSet k, f x)
        (fun k => ∑ y ∈ qPrimaryNormSet k, g y) n =
      ∑ z ∈ qPrimaryNormSet n, ∑ e ∈ qDivisors z, f e * g (toPrimary (z / e)) := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [LSeries.convolution_map_zero, qPrimaryNormSet_zero, Finset.sum_empty]
  rw [LSeries.convolution_def]
  dsimp only
  have hlhs : ∑ p ∈ n.divisorsAntidiagonal,
        (∑ x ∈ qPrimaryNormSet p.1, f x) * (∑ y ∈ qPrimaryNormSet p.2, g y) =
      ∑ ab ∈ n.divisorsAntidiagonal,
        ∑ xy ∈ qPrimaryNormSet ab.1 ×ˢ qPrimaryNormSet ab.2, f xy.1 * g xy.2 := by
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [Finset.sum_mul_sum, Finset.sum_product]
  rw [hlhs, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun s _ => (⟨toPrimary (s.2.1 * s.2.2), s.2.1⟩ : Σ _z : QGold, QGold))
    ?_ ?_ ?_ ?_
  · intro s hs
    rcases Finset.mem_sigma.mp hs with ⟨hab, hxy⟩
    rcases Nat.mem_divisorsAntidiagonal.mp hab with ⟨hprod, _⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rcases mem_qPrimaryNormSet.mp hx with ⟨hxp, hxn⟩
    rcases mem_qPrimaryNormSet.mp hy with ⟨hyp, hyn⟩
    have hmul_ne : s.2.1 * s.2.2 ≠ 0 := mul_ne_zero hxp.ne_zero hyp.ne_zero
    have hzp : IsPrimary (toPrimary (s.2.1 * s.2.2)) := toPrimary_isPrimary hmul_ne
    have hzn : qnorm (toPrimary (s.2.1 * s.2.2)) = n := by
      rw [qnorm_toPrimary, qnorm_mul, hxn, hyn, hprod]
    refine Finset.mem_sigma.mpr ⟨mem_qPrimaryNormSet.mpr ⟨hzp, hzn⟩, ?_⟩
    refine (mem_qDivisors hzp.ne_zero).mpr ⟨hxp, ?_⟩
    rw [(toPrimary_associated _).dvd_iff_dvd_right]
    exact dvd_mul_right _ _
  · intro s1 hs1 s2 hs2 heq
    rcases Finset.mem_sigma.mp hs1 with ⟨_, hxy1⟩
    rcases Finset.mem_sigma.mp hs2 with ⟨_, hxy2⟩
    rcases Finset.mem_product.mp hxy1 with ⟨hx1, hy1⟩
    rcases Finset.mem_product.mp hxy2 with ⟨hx2, hy2⟩
    rcases mem_qPrimaryNormSet.mp hx1 with ⟨hxp1, hxn1⟩
    rcases mem_qPrimaryNormSet.mp hy1 with ⟨hyp1, hyn1⟩
    rcases mem_qPrimaryNormSet.mp hx2 with ⟨hxp2, hxn2⟩
    rcases mem_qPrimaryNormSet.mp hy2 with ⟨hyp2, hyn2⟩
    have hfst : toPrimary (s1.2.1 * s1.2.2) = toPrimary (s2.2.1 * s2.2.2) := congrArg Sigma.fst heq
    have hsnd : s1.2.1 = s2.2.1 := by
      have := congrArg Sigma.snd heq; simpa using this
    have hass : Associated (s1.2.1 * s1.2.2) (s2.2.1 * s2.2.2) :=
      toPrimary_eq_iff_associated.mp hfst
    rw [hsnd] at hass
    have hy_ass : Associated s1.2.2 s2.2.2 := by
      rcases hass with ⟨u, hu⟩
      exact ⟨u, mul_left_cancel₀ hxp2.ne_zero (by rw [← mul_assoc, hu])⟩
    have hy_eq : s1.2.2 = s2.2.2 := by
      rw [← toPrimary_eq_of_isPrimary hyp1, ← toPrimary_eq_of_isPrimary hyp2, toPrimary_eq_iff_associated]
      exact hy_ass
    have hab_eq : s1.1 = s2.1 := Prod.ext (hxn1.symm.trans (hsnd ▸ hxn2))
      (hyn1.symm.trans (hy_eq ▸ hyn2))
    exact Sigma.ext hab_eq (heq_of_eq (Prod.ext hsnd hy_eq))
  · intro t ht
    rcases Finset.mem_sigma.mp ht with ⟨hz, he⟩
    rcases mem_qPrimaryNormSet.mp hz with ⟨hzp, hzn⟩
    have hcof := cofactor_mem_qDivisors hzp.ne_zero he
    have hep := ((mem_qDivisors hzp.ne_zero).mp he).1
    have hcp := ((mem_qDivisors hzp.ne_zero).mp hcof).1
    have hmul : toPrimary (t.2 * toPrimary (t.1 / t.2)) = t.1 := by
      rw [toPrimary_mul_cofactor hzp.ne_zero he, toPrimary_eq_of_isPrimary hzp]
    have hgn_mul : qnorm t.2 * qnorm (toPrimary (t.1 / t.2)) = n := by
      rw [← qnorm_mul, ← qnorm_toPrimary, hmul, hzn]
    refine ⟨⟨(qnorm t.2, qnorm (toPrimary (t.1 / t.2))), (t.2, toPrimary (t.1 / t.2))⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hgn_mul, hn0⟩,
        Finset.mem_product.mpr ⟨mem_qPrimaryNormSet.mpr ⟨hep, rfl⟩,
          mem_qPrimaryNormSet.mpr ⟨hcp, rfl⟩⟩⟩
    · exact Sigma.ext hmul (heq_of_eq rfl)
  · intro s hs
    rcases Finset.mem_sigma.mp hs with ⟨_, hxy⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rcases mem_qPrimaryNormSet.mp hx with ⟨hxp, _⟩
    rcases mem_qPrimaryNormSet.mp hy with ⟨hyp, _⟩
    have hdiv : toPrimary (toPrimary (s.2.1 * s.2.2) / s.2.1) = s.2.2 := by
      have hmul_ne : s.2.1 * s.2.2 ≠ 0 := mul_ne_zero hxp.ne_zero hyp.ne_zero
      have hzp := toPrimary_isPrimary hmul_ne
      have hd : s.2.1 ∣ toPrimary (s.2.1 * s.2.2) :=
        (toPrimary_associated _).dvd_iff_dvd_right.mpr (dvd_mul_right _ _)
      have he_mem : s.2.1 ∈ qDivisors (toPrimary (s.2.1 * s.2.2)) :=
        (mem_qDivisors hzp.ne_zero).mpr ⟨hxp, hd⟩
      have hpmc := toPrimary_mul_cofactor hzp.ne_zero he_mem
      rw [toPrimary_eq_of_isPrimary hzp] at hpmc
      have hass_prod := toPrimary_eq_iff_associated.mp hpmc
      rcases hass_prod with ⟨u, hu⟩
      have hass : Associated (toPrimary (toPrimary (s.2.1 * s.2.2) / s.2.1)) s.2.2 :=
        ⟨u, mul_left_cancel₀ hxp.ne_zero (by rw [← mul_assoc, hu])⟩
      have hcp := ((mem_qDivisors hzp.ne_zero).mp (cofactor_mem_qDivisors hzp.ne_zero he_mem)).1
      rw [← toPrimary_eq_of_isPrimary hcp]
      exact (toPrimary_eq_iff_associated.mpr hass).trans (toPrimary_eq_of_isPrimary hyp)
    simp only [hdiv]

lemma qMuCoeff_conv_qDirCoeff {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) :
    LSeries.convolution (qMuCoeff χ m) (qDirCoeff χ m) = LSeries.delta := by
  ext n
  have hconv := qPrimaryNormSet_conv (fun x => (qMu x : ℂ) * psiChar χ m x) (psiChar χ m) n
  change LSeries.convolution (qMuCoeff χ m) (qDirCoeff χ m) n = _ at hconv
  rw [hconv]
  have hrew : ∀ z ∈ qPrimaryNormSet n,
      ∑ e ∈ qDivisors z, ((qMu e : ℂ) * psiChar χ m e) * psiChar χ m (toPrimary (z / e)) =
        psiChar χ m z * ∑ e ∈ qDivisors z, (qMu e : ℂ) := by
    intro z hz
    have hzp := (mem_qPrimaryNormSet.mp hz).1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e hde => ?_
    have hep := ((mem_qDivisors hzp.ne_zero).mp hde).1
    have hcp := ((mem_qDivisors hzp.ne_zero).mp (cofactor_mem_qDivisors hzp.ne_zero hde)).1
    have hmul : psiChar χ m e * psiChar χ m (toPrimary (z / e)) = psiChar χ m z := by
      rw [← psiChar_toPrimary_mul hd χ m hep hcp,
        toPrimary_mul_cofactor hzp.ne_zero hde, toPrimary_eq_of_isPrimary hzp]
    calc ((qMu e : ℂ) * psiChar χ m e) * psiChar χ m (toPrimary (z / e))
        = (psiChar χ m e * psiChar χ m (toPrimary (z / e))) * (qMu e : ℂ) := by ring
      _ = psiChar χ m z * (qMu e : ℂ) := by rw [hmul]
  rw [Finset.sum_congr rfl hrew]
  by_cases hn1 : n = 1
  · subst hn1
    have hd1 : qDivisors 1 = {1} := by
      ext e; simp only [mem_qDivisors one_ne_zero, Finset.mem_singleton]
      constructor
      · rintro ⟨hep, he1⟩
        have hu : IsUnit e := isUnit_of_dvd_one he1
        rcases hu with ⟨u, rfl⟩
        rw [← toPrimary_eq_of_isPrimary hep, ← toPrimary_one, toPrimary_eq_iff_associated]
        exact ⟨u⁻¹, by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]⟩
      · rintro rfl; exact ⟨isPrimary_one, dvd_refl 1⟩
    simp [qPrimaryNormSet_one, hd1, qMu_one, psiChar_one, LSeries.delta]
  · simp only [LSeries.delta, ite_eq_right hn1]
    refine Finset.sum_eq_zero fun z hz => ?_
    rcases mem_qPrimaryNormSet.mp hz with ⟨hzp, hzn⟩
    have hnu : ¬ IsUnit z := fun hu => hn1 (hzn ▸ (qnorm_eq_one_iff z).mpr hu)
    have hmu0 : ∑ e ∈ qDivisors z, qMu e = 0 := by
      rw [sum_qDivisors_qMu hzp.ne_zero, ite_eq_right hnu]
    have hmuC : ∑ e ∈ qDivisors z, (qMu e : ℂ) = 0 := by exact_mod_cast hmu0
    rw [hmuC, mul_zero]

lemma qPrimeCoeff_conv_qDirCoeff {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) :
    LSeries.convolution (qPrimeCoeff χ m) (qDirCoeff χ m) = LSeries.logMul (qDirCoeff χ m) := by
  ext n
  have hconv := qPrimaryNormSet_conv (fun x => (qLambda x : ℂ) * psiChar χ m x) (psiChar χ m) n
  change LSeries.convolution (qPrimeCoeff χ m) (qDirCoeff χ m) n = _ at hconv
  rw [hconv]
  have hrew : ∀ z ∈ qPrimaryNormSet n,
      ∑ e ∈ qDivisors z, ((qLambda e : ℂ) * psiChar χ m e) * psiChar χ m (toPrimary (z / e)) =
        (Real.log (n : ℝ) : ℂ) * psiChar χ m z := by
    intro z hz
    rcases mem_qPrimaryNormSet.mp hz with ⟨hzp, hzn⟩
    have hsum_lam : ∑ e ∈ qDivisors z, (qLambda e : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      rw [← hzn, ← Complex.ofReal_sum, sum_qDivisors_qLambda hzp.ne_zero]
    rw [← hsum_lam, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e hde => ?_
    have hep := ((mem_qDivisors hzp.ne_zero).mp hde).1
    have hcp := ((mem_qDivisors hzp.ne_zero).mp (cofactor_mem_qDivisors hzp.ne_zero hde)).1
    have hmul : psiChar χ m e * psiChar χ m (toPrimary (z / e)) = psiChar χ m z := by
      rw [← psiChar_toPrimary_mul hd χ m hep hcp,
        toPrimary_mul_cofactor hzp.ne_zero hde, toPrimary_eq_of_isPrimary hzp]
    calc ((qLambda e : ℂ) * psiChar χ m e) * psiChar χ m (toPrimary (z / e))
        = (qLambda e : ℂ) * (psiChar χ m e * psiChar χ m (toPrimary (z / e))) := by ring
      _ = (qLambda e : ℂ) * psiChar χ m z := by rw [hmul]
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
  simp only [LSeries.logMul, qDirCoeff]
  rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]

lemma LSeries_qDirCoeff_ne_zero {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ)
    {s : ℂ} (hs : 1 < s.re) : LSeries (qDirCoeff χ m) s ≠ 0 := by
  have hmul : LSeries (qMuCoeff χ m) s * LSeries (qDirCoeff χ m) s = 1 := by
    rw [← LSeries_convolution' (LSeriesSummable_qMuCoeff hd χ m hs) (LSeriesSummable_qDirCoeff hd χ m hs),
      qMuCoeff_conv_qDirCoeff hd χ m, LSeries_delta]
    rfl
  exact right_ne_zero_of_mul (hmul.symm ▸ one_ne_zero)

lemma LSeries_qPrimeCoeff_eq_neg_logDeriv {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (qPrimeCoeff χ m) s = -deriv (LSeries (qDirCoeff χ m)) s / LSeries (qDirCoeff χ m) s := by
  have hne := LSeries_qDirCoeff_ne_zero hd χ m hs
  have habs : LSeries.abscissaOfAbsConv (qDirCoeff χ m) < (s.re : EReal) :=
    lt_of_le_of_lt (abscissaOfAbsConv_qDirCoeff_le_one hd χ m) (by exact_mod_cast hs)
  have hderiv := LSeries_deriv habs
  have hconv := LSeries_convolution' (LSeriesSummable_qPrimeCoeff hd χ m hs)
    (LSeriesSummable_qDirCoeff hd χ m hs)
  rw [qPrimeCoeff_conv_qDirCoeff hd χ m] at hconv
  rw [eq_div_iff hne, hderiv, neg_neg, ← hconv]

/-- Exponential identity `L(s, χ, m) = exp(LSeries (qLogCoeff χ m) s)` for `Re(s) > 1`. -/
theorem LSeries_qDirCoeff_eq_exp_qLogCoeff {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (qDirCoeff χ m) s = Complex.exp (LSeries (qLogCoeff χ m) s) := by
  let H : ℂ → ℂ := fun z => LSeries (qDirCoeff χ m) z * Complex.exp (-LSeries (qLogCoeff χ m) z)
  have hderiv_zero : ∀ z ∈ {w : ℂ | 1 < w.re}, deriv H z = 0 := by
    intro z hz
    have habs1 : LSeries.abscissaOfAbsConv (qDirCoeff χ m) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_qDirCoeff_le_one hd χ m) (by exact_mod_cast hz)
    have habs2 : LSeries.abscissaOfAbsConv (qLogCoeff χ m) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_qLogCoeff_le_one hd χ m) (by exact_mod_cast hz)
    have hd1 := LSeries_hasDerivAt habs1
    have hd2 := (LSeries_hasDerivAt habs2).neg.cexp
    have hdH := hd1.mul hd2
    have hderivH : deriv H z =
        -LSeries (LSeries.logMul (qDirCoeff χ m)) z * Complex.exp (-LSeries (qLogCoeff χ m) z) +
          LSeries (qDirCoeff χ m) z *
            (Complex.exp (-LSeries (qLogCoeff χ m) z) * - -LSeries (LSeries.logMul (qLogCoeff χ m)) z) :=
      hdH.deriv
    rw [hderivH]
    have hlog_eq : LSeries (LSeries.logMul (qLogCoeff χ m)) z = LSeries (qPrimeCoeff χ m) z := by
      refine LSeries_congr (fun {n} _ => ?_) z
      simp only [LSeries.logMul, qLogCoeff]
      by_cases h1 : n = 1
      · subst h1; simp [qPrimeCoeff_one]
      · have hgt : ¬ n ≤ 1 := by omega
        rw [ite_eq_right hgt]
        have hlogne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
        have hclog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
        rw [hclog]
        field_simp [hlogne]
    have hconv : LSeries (LSeries.logMul (qDirCoeff χ m)) z =
        LSeries (qPrimeCoeff χ m) z * LSeries (qDirCoeff χ m) z := by
      rw [← qPrimeCoeff_conv_qDirCoeff hd χ m]
      exact LSeries_convolution' (LSeriesSummable_qPrimeCoeff hd χ m hz)
        (LSeriesSummable_qDirCoeff hd χ m hz)
    rw [hlog_eq, hconv]
    ring
  have hopen_set : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv_set : Convex ℝ {w : ℂ | 1 < w.re} := convex_halfSpace_re_gt 1
  have hdiff : DifferentiableOn ℂ H {w : ℂ | 1 < w.re} := by
    intro z hz
    have habs1 : LSeries.abscissaOfAbsConv (qDirCoeff χ m) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_qDirCoeff_le_one hd χ m) (by exact_mod_cast hz)
    have habs2 : LSeries.abscissaOfAbsConv (qLogCoeff χ m) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_qLogCoeff_le_one hd χ m) (by exact_mod_cast hz)
    exact ((LSeries_hasDerivAt habs1).differentiableAt.mul
      (LSeries_hasDerivAt habs2).differentiableAt.neg.cexp).differentiableWithinAt
  have hconst : ∀ z ∈ {w : ℂ | 1 < w.re}, H z = H 2 := fun z hz =>
    hopen_set.is_const_of_deriv_eq_zero hconv_set.isPreconnected hdiff hderiv_zero hz (by norm_num)
  have htend : Tendsto (fun x : ℝ => H (x : ℂ)) atTop (𝓝 1) := by
    have h1 := LSeries.tendsto_atTop (f := qDirCoeff χ m)
      (lt_of_le_of_lt (abscissaOfAbsConv_qDirCoeff_le_one hd χ m) (EReal.coe_lt_top 1))
    have h2 := LSeries.tendsto_atTop (f := qLogCoeff χ m)
      (lt_of_le_of_lt (abscissaOfAbsConv_qLogCoeff_le_one hd χ m) (EReal.coe_lt_top 1))
    rw [qDirCoeff_one] at h1
    rw [qLogCoeff_one] at h2
    have h3 : Tendsto (fun x : ℝ => Complex.exp (-LSeries (qLogCoeff χ m) (x : ℂ))) atTop
        (𝓝 (Complex.exp (-0))) := (Complex.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp h2
    simpa only [neg_zero, Complex.exp_zero, mul_one] using h1.mul h3
  have hev_const : ∀ᶠ x : ℝ in atTop, H (x : ℂ) = H 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact hconst (x : ℂ) (by simpa using hx)
  have hH2 : H 2 = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev_const.mono fun _ h => h.symm)) htend
  have hHs : H s = 1 := (hconst s hs).trans hH2
  dsimp [H] at hHs
  calc LSeries (qDirCoeff χ m) s
      = (LSeries (qDirCoeff χ m) s * Complex.exp (-LSeries (qLogCoeff χ m) s)) *
          Complex.exp (LSeries (qLogCoeff χ m) s) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (LSeries (qLogCoeff χ m) s) := by rw [hHs, one_mul]

set_option maxHeartbeats 400000 in
/-- The 3-4-1 trigonometric inequality for Hecke Grössencharakter L-series on `Re(s) > 1`. -/
theorem qLSeries_three_four_one {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖LSeries (qDirCoeff (1 : QChar d) 0) (σ : ℂ)‖ ^ 3 *
      ‖LSeries (qDirCoeff χ m) ((σ : ℂ) + I * t)‖ ^ 4 *
      ‖LSeries (qDirCoeff (χ ^ 2) (sqFreq χ m)) ((σ : ℂ) + 2 * I * t)‖ := by
  rw [LSeries_qDirCoeff_eq_exp_qLogCoeff hd (1 : QChar d) 0 (by simpa using hσ),
    LSeries_qDirCoeff_eq_exp_qLogCoeff hd χ m (by simp; linarith only [hσ]),
    LSeries_qDirCoeff_eq_exp_qLogCoeff hd (χ ^ 2) (sqFreq χ m) (by simp; linarith only [hσ])]
  simp only [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.2
  have hs1 := LSeriesSummable_qLogCoeff hd (1 : QChar d) 0 (s := (σ : ℂ)) (by simpa using hσ)
  have hs2 := LSeriesSummable_qLogCoeff hd χ m (s := (σ : ℂ) + I * t) (by simp; linarith only [hσ])
  have hs3 := LSeriesSummable_qLogCoeff hd (χ ^ 2) (sqFreq χ m) (s := (σ : ℂ) + 2 * I * t)
    (by simp; linarith only [hσ])
  have hre1 : (LSeries (qLogCoeff (1 : QChar d) 0) (σ : ℂ)).re =
      ∑' n : ℕ, (LSeries.term (qLogCoeff (1 : QChar d) 0) (σ : ℂ) n).re :=
    Complex.re_tsum hs1
  have hre2 : (LSeries (qLogCoeff χ m) ((σ : ℂ) + I * t)).re =
      ∑' n : ℕ, (LSeries.term (qLogCoeff χ m) ((σ : ℂ) + I * t) n).re :=
    Complex.re_tsum hs2
  have hre3 : (LSeries (qLogCoeff (χ ^ 2) (sqFreq χ m)) ((σ : ℂ) + 2 * I * t)).re =
      ∑' n : ℕ, (LSeries.term (qLogCoeff (χ ^ 2) (sqFreq χ m)) ((σ : ℂ) + 2 * I * t) n).re :=
    Complex.re_tsum hs3
  have hr1 : Summable (fun n => (LSeries.term (qLogCoeff (1 : QChar d) 0) (σ : ℂ) n).re) :=
    Complex.reCLM.summable hs1
  have hr2 : Summable (fun n => (LSeries.term (qLogCoeff χ m) ((σ : ℂ) + I * t) n).re) :=
    Complex.reCLM.summable hs2
  have hr3 : Summable (fun n => (LSeries.term (qLogCoeff (χ ^ 2) (sqFreq χ m)) ((σ : ℂ) + 2 * I * t) n).re) :=
    Complex.reCLM.summable hs3
  rw [hre1, hre2, hre3]
  simp only [Nat.cast_ofNat]
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hr1.mul_left 3).tsum_add (hr2.mul_left 4),
    ← ((hr1.mul_left 3).add (hr2.mul_left 4)).tsum_add hr3]
  refine tsum_nonneg fun n => ?_
  by_cases hn1 : n ≤ 1
  · interval_cases n <;> simp [LSeries.term, qLogCoeff]
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  simp only [LSeries.term_of_ne_zero hn0, qLogCoeff, ite_eq_right hn1, qPrimeCoeff]
  have hcpow1 : (n : ℂ) ^ ((σ : ℂ)) = ((n : ℝ) ^ σ : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnpos.le]
  have hcpow2 : ((n : ℂ) ^ ((σ : ℂ) + I * t))⁻¹ =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * t)) := by
    rw [← Complex.cpow_neg, show -((σ : ℂ) + I * t) = ((-σ : ℝ) : ℂ) + (-(I * t)) by push_cast; ring,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn0), ← Complex.ofReal_natCast,
      Complex.ofReal_cpow hnpos.le]
  have hcpow3 : ((n : ℂ) ^ ((σ : ℂ) + 2 * I * t))⁻¹ =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(I * t))) ^ 2 := by
    rw [← Complex.cpow_neg,
      show -((σ : ℂ) + 2 * I * t) = ((-σ : ℝ) : ℂ) + (-(I * t) + -(I * t)) by push_cast; ring,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn0),
      Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn0),
      ← Complex.ofReal_natCast, Complex.ofReal_cpow hnpos.le, sq]
  have hphase_norm : ‖(n : ℂ) ^ (-(I * t))‖ = 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
    simp
  have hrew1 : ((∑ z ∈ qPrimaryNormSet n, (qLambda z : ℂ) * psiChar (1 : QChar d) 0 z) /
      (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ (σ : ℂ)).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ qPrimaryNormSet n, qLambda z * (psiChar (1 : QChar d) 0 z).re := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hcpow1, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
      mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_neg hnpos.le,
      mul_comm _ ((((Real.log (n : ℝ))⁻¹ * _) : ℝ) : ℂ),
      Complex.re_ofReal_mul, Complex.re_sum]
    have h1 : (Real.log (n : ℝ))⁻¹ * (n : ℝ) ^ (-σ) = (n : ℝ) ^ (-σ) / Real.log (n : ℝ) := by ring
    rw [h1]; congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  have hrew2 : ((∑ z ∈ qPrimaryNormSet n, (qLambda z : ℂ) * psiChar χ m z) /
      (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((σ : ℂ) + I * t)).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ qPrimaryNormSet n, qLambda z * (psiChar χ m z * (n : ℂ) ^ (-(I * t))).re := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hcpow2, ← Complex.ofReal_inv]
    have hmov : (∑ z ∈ qPrimaryNormSet n, (qLambda z : ℂ) * psiChar χ m z) *
          (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * t))) =
        ((((n : ℝ) ^ (-σ) / Real.log (n : ℝ) : ℝ) : ℂ)) *
          ∑ z ∈ qPrimaryNormSet n, (qLambda z : ℂ) * (psiChar χ m z * (n : ℂ) ^ (-(I * t))) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by push_cast; ring
    rw [hmov, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  have hrew3 : ((∑ z ∈ qPrimaryNormSet n, (qLambda z : ℂ) * psiChar (χ ^ 2) (sqFreq χ m) z) /
      (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((σ : ℂ) + 2 * I * t)).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ qPrimaryNormSet n, qLambda z * ((psiChar χ m z * (n : ℂ) ^ (-(I * t))) ^ 2).re := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hcpow3, ← Complex.ofReal_inv]
    have hmov : (∑ z ∈ qPrimaryNormSet n, (qLambda z : ℂ) * psiChar (χ ^ 2) (sqFreq χ m) z) *
          (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(I * t))) ^ 2) =
        ((((n : ℝ) ^ (-σ) / Real.log (n : ℝ) : ℝ) : ℂ)) *
          ∑ z ∈ qPrimaryNormSet n, (qLambda z : ℂ) * ((psiChar χ m z * (n : ℂ) ^ (-(I * t))) ^ 2) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← psiChar_sq hd χ m z, mul_pow]; push_cast; ring
    rw [hmov, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  rw [hrew1, hrew2, hrew3]
  have hcomb : (3 : ℝ) * (((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ qPrimaryNormSet n, qLambda z * (psiChar (1 : QChar d) 0 z).re) +
      (4 : ℝ) * (((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ qPrimaryNormSet n, qLambda z * (psiChar χ m z * (n : ℂ) ^ (-(I * t))).re) +
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ qPrimaryNormSet n, qLambda z * ((psiChar χ m z * (n : ℂ) ^ (-(I * t))) ^ 2).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ qPrimaryNormSet n, qLambda z *
          (3 * (psiChar (1 : QChar d) 0 z).re +
           4 * (psiChar χ m z * (n : ℂ) ^ (-(I * t))).re +
           ((psiChar χ m z * (n : ℂ) ^ (-(I * t))) ^ 2).re) := by
    rw [← mul_assoc 3, ← mul_assoc 4, mul_comm 3 ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)),
      mul_comm 4 ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)), mul_assoc, mul_assoc,
      ← mul_add, ← mul_add]
    refine congrArg (fun x => ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) * x) ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hcomb]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z hz => mul_nonneg (qLambda_nonneg z) ?_)
  have hztp : IsTP z := (mem_qPrimaryNormSet.mp hz).1.isTP
  by_cases hcop : IsCoprime z d
  · have h1 : (psiChar (1 : QChar d) 0 z).re = 1 := by
      rw [psiChar_one_zero hd hztp, ite_eq_left hcop]; simp
    set u : ℂ := psiChar χ m z * (n : ℂ) ^ (-(I * t))
    have hu : ‖u‖ ≤ 1 := by
      dsimp [u]; rw [norm_mul, hphase_norm, mul_one]; exact norm_psiChar_le_one hd χ m z
    have hsq : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
      have hn2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith only [hu, norm_nonneg u, hn2]
    have hu2 : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by rw [sq, Complex.mul_re]; ring
    rw [h1, hu2]
    nlinarith only [hsq, sq_nonneg (u.re + 1)]
  · have h1 : psiChar (1 : QChar d) 0 z = 0 := psiChar_eq_zero_of_not_isCoprime _ 0 hcop
    have h2 : psiChar χ m z = 0 := psiChar_eq_zero_of_not_isCoprime χ m hcop
    simp [h1, h2]

/-!
### Section 2: Finite Euler Factor for Principal Character `1_d`
-/

/-- Finite Euler factor `∏_{p ∣ d} (1 - N(p)^{-s})` relating `L(s, 1_d, 0)` to `qZeta s`. -/
def qEulerFactor (d : QGold) (s : ℂ) : ℂ :=
  ∏ p ∈ qPrimeDivisors d, (1 - (qnorm p : ℂ) ^ (-s))

lemma qEulerFactor_eq_sum_qDivisors {d : QGold} (hd : d ≠ 0) (s : ℂ) :
    qEulerFactor d s = ∑ e ∈ qDivisors d, (qMu e : ℂ) * (qnorm e : ℂ) ^ (-s) := by
  unfold qEulerFactor
  rw [Finset.prod_sub]
  have hsum_pow : ∑ S ∈ (qPrimeDivisors d).powerset,
      ((-1 : ℂ) ^ S.card * ∏ p ∈ S, (qnorm p : ℂ) ^ (-s)) =
      ∑ e ∈ (qDivisors d).filter Squarefree, (qMu e : ℂ) * (qnorm e : ℂ) ^ (-s) := by
    refine Finset.sum_bij (fun S _ => toPrimary (∏ p ∈ S, p)) ?_ ?_ ?_ ?_
    · intro S hS
      have hsub := Finset.mem_powerset.mp hS
      have hne : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
        ((mem_qPrimeDivisors hd).mp (hsub hp)).2.1.ne_zero
      have hprim := toPrimary_isPrimary hne
      have hsq : Squarefree (toPrimary (∏ p ∈ S, p)) := by
        rw [squarefree_iff_qVal_le_one hprim.ne_zero]
        intro q hq
        have hq1 := ((mem_qPrimeDivisors hprim.ne_zero).mp hq).1
        have hq2 := ((mem_qPrimeDivisors hprim.ne_zero).mp hq).2.1
        rw [qVal_toPrimary hne hq2,
          qVal_prod (fun p hp => ((mem_qPrimeDivisors hd).mp (hsub hp)).2.1.ne_zero) hq2]
        have hterm : ∀ p ∈ S, qVal p q = if p = q then 1 else 0 := fun p hp => by
          by_cases hpq : p = q
          · subst hpq; simp [qVal_self_of_prime hq2]
          · simp [hpq, qVal_prime_of_ne ((mem_qPrimeDivisors hd).mp (hsub hp)).1
              ((mem_qPrimeDivisors hd).mp (hsub hp)).2.1 hq1 hq2 hpq]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs <;> omega
      have hdvd : toPrimary (∏ p ∈ S, p) ∣ d := by
        rw [(toPrimary_associated _).dvd_iff_dvd_left]
        have h1 : (∏ p ∈ S, p) ∣ ∏ p ∈ qPrimeDivisors d, p ^ qVal d p := by
          calc (∏ p ∈ S, p) ∣ ∏ p ∈ S, p ^ qVal d p := Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
                dvd_pow_self p ((qVal_pos_iff hd ((mem_qPrimeDivisors hd).mp (hsub hp)).2.1).mpr
                  ((mem_qPrimeDivisors hd).mp (hsub hp)).2.2).ne'
            _ ∣ ∏ p ∈ qPrimeDivisors d, p ^ qVal d p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
        exact dvd_trans h1 (associated_prod_qPrimeDivisors d hd).dvd
      exact Finset.mem_filter.mpr ⟨(mem_qDivisors hd).mpr ⟨hprim, hdvd⟩, hsq⟩
    · intro S1 hS1 S2 hS2 heq
      have hsub1 := Finset.mem_powerset.mp hS1
      have hsub2 := Finset.mem_powerset.mp hS2
      have hne1 : (∏ p ∈ S1, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
        ((mem_qPrimeDivisors hd).mp (hsub1 hp)).2.1.ne_zero
      have hne2 : (∏ p ∈ S2, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
        ((mem_qPrimeDivisors hd).mp (hsub2 hp)).2.1.ne_zero
      ext q
      by_cases hqd : q ∈ qPrimeDivisors d
      · have hq1 := ((mem_qPrimeDivisors hd).mp hqd).1
        have hq2 := ((mem_qPrimeDivisors hd).mp hqd).2.1
        have hveq : qVal (∏ p ∈ S1, p) q = qVal (∏ p ∈ S2, p) q := by
          rw [← qVal_toPrimary hne1 hq2, heq, qVal_toPrimary hne2 hq2]
        rw [qVal_prod (fun p hp => ((mem_qPrimeDivisors hd).mp (hsub1 hp)).2.1.ne_zero) hq2,
          qVal_prod (fun p hp => ((mem_qPrimeDivisors hd).mp (hsub2 hp)).2.1.ne_zero) hq2] at hveq
        have ht1 : ∀ p ∈ S1, qVal p q = if p = q then 1 else 0 := fun p hp => by
          by_cases hpq : p = q
          · subst hpq; simp [qVal_self_of_prime hq2]
          · simp [hpq, qVal_prime_of_ne ((mem_qPrimeDivisors hd).mp (hsub1 hp)).1
              ((mem_qPrimeDivisors hd).mp (hsub1 hp)).2.1 hq1 hq2 hpq]
        have ht2 : ∀ p ∈ S2, qVal p q = if p = q then 1 else 0 := fun p hp => by
          by_cases hpq : p = q
          · subst hpq; simp [qVal_self_of_prime hq2]
          · simp [hpq, qVal_prime_of_ne ((mem_qPrimeDivisors hd).mp (hsub2 hp)).1
              ((mem_qPrimeDivisors hd).mp (hsub2 hp)).2.1 hq1 hq2 hpq]
        rw [Finset.sum_congr rfl ht1, Finset.sum_congr rfl ht2, Finset.sum_ite_eq', Finset.sum_ite_eq'] at hveq
        by_cases h1 : q ∈ S1 <;> by_cases h2 : q ∈ S2 <;> simp [h1, h2] at hveq ⊢
      · exact ⟨fun h => absurd (hsub1 h) hqd, fun h => absurd (hsub2 h) hqd⟩
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨hed, hsq⟩
      rcases (mem_qDivisors hd).mp hed with ⟨hep, hed_dvd⟩
      have hsub : qPrimeDivisors e ⊆ qPrimeDivisors d := fun p hp =>
        (mem_qPrimeDivisors hd).mpr ⟨((mem_qPrimeDivisors hep.ne_zero).mp hp).1,
          ((mem_qPrimeDivisors hep.ne_zero).mp hp).2.1,
          dvd_trans ((mem_qPrimeDivisors hep.ne_zero).mp hp).2.2 hed_dvd⟩
      refine ⟨qPrimeDivisors e, Finset.mem_powerset.mpr hsub, ?_⟩
      have hprod_eq : ∏ p ∈ qPrimeDivisors e, p = ∏ p ∈ qPrimeDivisors e, p ^ qVal e p := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have h1 : 1 ≤ qVal e p := (qVal_pos_iff hep.ne_zero
          ((mem_qPrimeDivisors hep.ne_zero).mp hp).2.1).mpr ((mem_qPrimeDivisors hep.ne_zero).mp hp).2.2
        have hle := (squarefree_iff_qVal_le_one hep.ne_zero).mp hsq p hp
        have hval1 : qVal e p = 1 := by omega
        rw [hval1, pow_one]
      rw [hprod_eq]
      exact (toPrimary_eq_iff_associated.mpr (associated_prod_qPrimeDivisors e hep.ne_zero)).trans
        (toPrimary_eq_of_isPrimary hep)
    · intro S hS
      have hsub := Finset.mem_powerset.mp hS
      have hne : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
        ((mem_qPrimeDivisors hd).mp (hsub hp)).2.1.ne_zero
      have hprim := toPrimary_isPrimary hne
      have hpf : qPrimeDivisors (toPrimary (∏ p ∈ S, p)) = S := by
        ext q
        rw [qPrimeDivisors_of_associated (toPrimary_associated _), mem_qPrimeDivisors hne]
        constructor
        · rintro ⟨hq1, hq2, hqd⟩
          have hpos : 0 < qVal (∏ p ∈ S, p) q := (qVal_pos_iff hne hq2).mpr hqd
          rw [qVal_prod (fun p hp => ((mem_qPrimeDivisors hd).mp (hsub hp)).2.1.ne_zero) hq2] at hpos
          have hterm : ∀ p ∈ S, qVal p q = if p = q then 1 else 0 := fun p hp => by
            by_cases hpq : p = q
            · subst hpq; simp [qVal_self_of_prime hq2]
            · simp [hpq, qVal_prime_of_ne ((mem_qPrimeDivisors hd).mp (hsub hp)).1
                ((mem_qPrimeDivisors hd).mp (hsub hp)).2.1 hq1 hq2 hpq]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hpos
          by_contra hnot; simp [hnot] at hpos
        · intro hq
          exact ⟨((mem_qPrimeDivisors hd).mp (hsub hq)).1,
            ((mem_qPrimeDivisors hd).mp (hsub hq)).2.1, Finset.dvd_prod_of_mem _ hq⟩
      have hsq : Squarefree (toPrimary (∏ p ∈ S, p)) := by
        rw [squarefree_iff_qVal_le_one hprim.ne_zero]
        intro q hq
        have hq1 := ((mem_qPrimeDivisors hprim.ne_zero).mp hq).1
        have hq2 := ((mem_qPrimeDivisors hprim.ne_zero).mp hq).2.1
        rw [qVal_toPrimary hne hq2,
          qVal_prod (fun p hp => ((mem_qPrimeDivisors hd).mp (hsub hp)).2.1.ne_zero) hq2]
        have hterm : ∀ p ∈ S, qVal p q = if p = q then 1 else 0 := fun p hp => by
          by_cases hpq : p = q
          · subst hpq; simp [qVal_self_of_prime hq2]
          · simp [hpq, qVal_prime_of_ne ((mem_qPrimeDivisors hd).mp (hsub hp)).1
              ((mem_qPrimeDivisors hd).mp (hsub hp)).2.1 hq1 hq2 hpq]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs <;> omega
      have hmu : (qMu (toPrimary (∏ p ∈ S, p)) : ℂ) = (-1 : ℂ) ^ S.card := by
        unfold qMu
        rw [ite_eq_right hprim.ne_zero, ite_eq_left hsq, hpf]
        push_cast; rfl
      have hpow : (qnorm (toPrimary (∏ p ∈ S, p)) : ℂ) ^ (-s) =
          ∏ p ∈ S, (qnorm p : ℂ) ^ (-s) := by
        rw [qnorm_toPrimary, qnorm_prod]
        clear hpf hsq hmu hne hS hsub hprim
        induction S using Finset.induction_on with
        | empty => simp
        | @insert p T hpT ih =>
          rw [Finset.prod_insert hpT, Finset.prod_insert hpT, Nat.cast_mul]
          have hpos1 : (0 : ℝ) ≤ (qnorm p : ℝ) := Nat.cast_nonneg _
          have hpos2 : (0 : ℝ) ≤ ((∏ q ∈ T, qnorm q : ℕ) : ℝ) := Nat.cast_nonneg _
          rw [← Complex.ofReal_natCast (qnorm p), ← Complex.ofReal_natCast (∏ q ∈ T, qnorm q),
            Complex.mul_cpow_ofReal_nonneg hpos1 hpos2, Complex.ofReal_natCast,
            Complex.ofReal_natCast, ih]
      rw [hmu, hpow]
  have hsum_all : ∑ e ∈ (qDivisors d).filter Squarefree, (qMu e : ℂ) * (qnorm e : ℂ) ^ (-s) =
      ∑ e ∈ qDivisors d, (qMu e : ℂ) * (qnorm e : ℂ) ^ (-s) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he => ?_
    by_cases h : Squarefree e
    · simp [h]
    · have he0 : e ≠ 0 := ((mem_qDivisors hd).mp he).1.ne_zero
      simp [qMu, he0, h]
  rw [← hsum_all, ← hsum_pow]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Finset.prod_const, one_pow, mul_one]

lemma LSeries_qDirCoeff_one_eq_eulerFactor_mul_qZeta {d : QGold} (hd : d ≠ 0)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (qDirCoeff (1 : QChar d) 0) s = qEulerFactor d s * qZeta s := by
  let a : ℕ → ℂ := fun n =>
    ∑ e ∈ (qDivisors d).filter (fun e => qnorm e = n), (qMu e : ℂ)
  have ha_fin : a =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop (qnorm d)] with n hn
    change ∑ e ∈ (qDivisors d).filter (fun e => qnorm e = n), (qMu e : ℂ) = 0
    refine Finset.sum_eq_zero fun e he => ?_
    exfalso
    have hle := qnorm_le_of_dvd hd ((mem_qDivisors hd).mp (Finset.mem_filter.mp he).1).2
    have heq := (Finset.mem_filter.mp he).2
    omega
  have ha_summ : LSeriesSummable a s :=
    (LSeriesSummable_congr' s ha_fin).2 LSeriesSummable_zero
  have ha_LSeries : LSeries a s = qEulerFactor d s := by
    rw [qEulerFactor_eq_sum_qDivisors hd s]
    have hsupp : ∀ n, n ∉ Finset.Icc 1 (qnorm d) → LSeries.term a s n = 0 := by
      intro n hn
      by_cases hn0 : n = 0
      · simp [hn0]
      · rw [LSeries.term_of_ne_zero hn0]
        have hgt : qnorm d < n := by
          simp only [Finset.mem_Icc, not_and, not_le] at hn
          exact hn (Nat.pos_of_ne_zero hn0)
        have ha0 : a n = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          exfalso
          have hle := qnorm_le_of_dvd hd ((mem_qDivisors hd).mp (Finset.mem_filter.mp he).1).2
          have heq := (Finset.mem_filter.mp he).2
          omega
        simp [ha0]
    rw [LSeries, tsum_eq_sum hsupp]
    have hrew : ∑ n ∈ Finset.Icc 1 (qnorm d), LSeries.term a s n =
        ∑ n ∈ Finset.Icc 1 (qnorm d),
          ∑ e ∈ (qDivisors d).filter (fun e => qnorm e = n), (qMu e : ℂ) * (qnorm e : ℂ) ^ (-s) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      rw [LSeries.term_of_ne_zero hn0, div_eq_mul_inv, ← Complex.cpow_neg]
      dsimp [a]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
    rw [hrew]
    refine Finset.sum_fiberwise_of_maps_to (fun e he => ?_) _
    have hed := (mem_qDivisors hd).mp he
    exact Finset.mem_Icc.mpr ⟨(qnorm_pos_iff e).mpr hed.1.ne_zero, qnorm_le_of_dvd hd hed.2⟩
  have hconv : LSeries.convolution a (fun n => (qRepCount n : ℂ)) = qDirCoeff (1 : QChar d) 0 := by
    funext n
    have ha_eq : ∀ k, a k = ∑ x ∈ qPrimaryNormSet k, (if x ∈ qDivisors d then (qMu x : ℂ) else 0) := by
      intro k
      show ∑ x ∈ (qDivisors d).filter (fun e => qnorm e = k), (qMu x : ℂ) = _
      rw [← Finset.sum_filter]
      congr 1; ext x
      simp only [Finset.mem_filter, mem_qDivisors hd, mem_qPrimaryNormSet]
      exact ⟨fun ⟨⟨hp, hdvd⟩, hgn⟩ => ⟨⟨hp, hgn⟩, ⟨hp, hdvd⟩⟩,
             fun ⟨⟨hp, hgn⟩, ⟨_, hdvd⟩⟩ => ⟨⟨hp, hdvd⟩, hgn⟩⟩
    have hr_eq : ∀ k, (qRepCount k : ℂ) = ∑ _y ∈ qPrimaryNormSet k, (1 : ℂ) := by
      intro k; simp [qRepCount]
    have hcf : LSeries.convolution a (fun k => (qRepCount k : ℂ)) =
        LSeries.convolution
          (fun k => ∑ x ∈ qPrimaryNormSet k, (if x ∈ qDivisors d then (qMu x : ℂ) else 0))
          (fun k => ∑ _y ∈ qPrimaryNormSet k, (1 : ℂ)) := by
      funext k; simp only [LSeries.convolution_def, ha_eq, hr_eq]
    rw [hcf, qPrimaryNormSet_conv]
    unfold qDirCoeff
    refine Finset.sum_congr rfl fun z hz => ?_
    rcases mem_qPrimaryNormSet.mp hz with ⟨hzp, _⟩
    simp only [mul_one, ← Finset.sum_filter]
    have hgcd_ne : EuclideanDomain.gcd z d ≠ 0 := fun h0 =>
      hd (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right z d))
    have hfilt : (qDivisors z).filter (fun e => e ∈ qDivisors d) =
        qDivisors (EuclideanDomain.gcd z d) := by
      ext e
      simp only [Finset.mem_filter, mem_qDivisors hzp.ne_zero, mem_qDivisors hd, mem_qDivisors hgcd_ne]
      exact ⟨fun ⟨⟨hep, hez⟩, ⟨_, hed⟩⟩ => ⟨hep, EuclideanDomain.dvd_gcd hez hed⟩,
             fun ⟨hep, heg⟩ => ⟨⟨hep, dvd_trans heg (EuclideanDomain.gcd_dvd_left z d)⟩,
               ⟨hep, dvd_trans heg (EuclideanDomain.gcd_dvd_right z d)⟩⟩⟩
    rw [hfilt]
    have hmu := sum_qDivisors_qMu hgcd_ne
    have hmuC : ∑ e ∈ qDivisors (EuclideanDomain.gcd z d), (qMu e : ℂ) =
        if IsUnit (EuclideanDomain.gcd z d) then 1 else 0 := by
      have : ((∑ e ∈ qDivisors (EuclideanDomain.gcd z d), qMu e : ℤ) : ℂ) =
          ((if IsUnit (EuclideanDomain.gcd z d) then (1 : ℤ) else 0 : ℤ) : ℂ) :=
        congrArg Int.cast hmu
      simpa using this
    rw [hmuC]
    have hcop_iff : IsUnit (EuclideanDomain.gcd z d) ↔ IsCoprime z d := by
      constructor
      · intro hu
        have hbez := EuclideanDomain.gcd_eq_gcd_ab z d
        rcases hu with ⟨u, hu⟩
        refine ⟨EuclideanDomain.gcdA z d * u.inv, EuclideanDomain.gcdB z d * u.inv, ?_⟩
        calc EuclideanDomain.gcdA z d * u.inv * z + EuclideanDomain.gcdB z d * u.inv * d
            = (z * EuclideanDomain.gcdA z d + d * EuclideanDomain.gcdB z d) * u.inv := by ring
          _ = EuclideanDomain.gcd z d * u.inv := by rw [← hbez]
          _ = u.val * u.inv := by rw [hu]
          _ = 1 := u.val_inv
      · rintro ⟨a', b', hab⟩
        exact isUnit_of_dvd_one ⟨a' * (z / EuclideanDomain.gcd z d) +
          b' * (d / EuclideanDomain.gcd z d), by
          have hz1 := EuclideanDomain.mul_div_cancel' hgcd_ne (EuclideanDomain.gcd_dvd_left z d)
          have hd1 := EuclideanDomain.mul_div_cancel' hgcd_ne (EuclideanDomain.gcd_dvd_right z d)
          calc 1 = a' * z + b' * d := hab.symm
            _ = a' * (EuclideanDomain.gcd z d * (z / EuclideanDomain.gcd z d)) +
                b' * (EuclideanDomain.gcd z d * (d / EuclideanDomain.gcd z d)) := by rw [hz1, hd1]
            _ = EuclideanDomain.gcd z d * (a' * (z / EuclideanDomain.gcd z d) +
                b' * (d / EuclideanDomain.gcd z d)) := by ring⟩
    rw [psiChar_one_zero hd hzp.isTP]
    by_cases hcop : IsCoprime z d
    · rw [ite_eq_left (hcop_iff.mpr hcop), ite_eq_left hcop]
    · rw [ite_eq_right (fun hu => hcop (hcop_iff.mp hu)), ite_eq_right hcop]
  rw [← hconv, LSeries_convolution' ha_summ (LSeriesSummable_qRepCount hs), ha_LSeries,
    LSeries_qRepCount_eq_qZeta hs]

/-- Polynomial-in-`qnorm d ^ ε` bound on `qEulerFactor d s` for `Re(s) ≥ 0`. -/
theorem norm_qEulerFactor_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : QGold, d ≠ 0 → ∀ s : ℂ, 0 ≤ s.re →
      ‖qEulerFactor d s‖ ≤ C * (qnorm d : ℝ) ^ ε := by
  let M : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  let C : ℝ := (2 : ℝ) ^ (qPrimaryPrimes M).card
  refine ⟨C, by dsimp [C]; positivity, fun d hd s hs => ?_⟩
  unfold qEulerFactor
  rw [norm_prod]
  have hfac : ∀ p ∈ qPrimeDivisors d, ‖(1 : ℂ) - (qnorm p : ℂ) ^ (-s)‖ ≤ 2 := by
    intro p hp
    have h4 : 2 ≤ qnorm p := two_le_qnorm_of_prime ((mem_qPrimeDivisors hd).mp hp).2.1
    have hppos : (0 : ℝ) < qnorm p := by exact_mod_cast (by omega : 0 < qnorm p)
    calc ‖(1 : ℂ) - (qnorm p : ℂ) ^ (-s)‖
        ≤ ‖(1 : ℂ)‖ + ‖(qnorm p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ = 1 + (qnorm p : ℝ) ^ (-s.re) := by
          rw [norm_one, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hppos,
            Complex.neg_re]
      _ ≤ 1 + 1 := add_le_add le_rfl (Real.rpow_le_one_of_one_le_of_nonpos
            (by exact_mod_cast (by omega : 1 ≤ qnorm p)) (by linarith only [hs]))
      _ = 2 := by norm_num
  let S1 := (qPrimeDivisors d).filter (fun p => qnorm p ≤ M)
  let S2 := (qPrimeDivisors d).filter (fun p => ¬ qnorm p ≤ M)
  have hsplit : ∏ p ∈ qPrimeDivisors d, ‖(1 : ℂ) - (qnorm p : ℂ) ^ (-s)‖ =
      (∏ p ∈ S1, ‖(1 : ℂ) - (qnorm p : ℂ) ^ (-s)‖) *
        (∏ p ∈ S2, ‖(1 : ℂ) - (qnorm p : ℂ) ^ (-s)‖) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [hsplit]
  have h1 : ∏ p ∈ S1, ‖(1 : ℂ) - (qnorm p : ℂ) ^ (-s)‖ ≤ C := by
    have hsub : S1 ⊆ qPrimaryPrimes M := fun p hp =>
      mem_qPrimaryPrimes.mpr ⟨((mem_qPrimeDivisors hd).mp (Finset.mem_filter.mp hp).1).1,
        ((mem_qPrimeDivisors hd).mp (Finset.mem_filter.mp hp).1).2.1,
        (Finset.mem_filter.mp hp).2⟩
    calc ∏ p ∈ S1, ‖(1 : ℂ) - (qnorm p : ℂ) ^ (-s)‖
        ≤ ∏ _p ∈ S1, (2 : ℝ) := by
          gcongr with p hp
          exact hfac p (Finset.mem_filter.mp hp).1
      _ = (2 : ℝ) ^ S1.card := Finset.prod_const _
      _ ≤ (2 : ℝ) ^ (qPrimaryPrimes M).card :=
          pow_le_pow_right₀ (by norm_num) (Finset.card_le_card hsub)
  have h2 : ∏ p ∈ S2, ‖(1 : ℂ) - (qnorm p : ℂ) ^ (-s)‖ ≤ (qnorm d : ℝ) ^ ε := by
    have hgt : ∀ p ∈ S2, 2 ≤ (qnorm p : ℝ) ^ ε := by
      intro p hp
      have hM : (M : ℝ) < (qnorm p : ℝ) := by
        have := (Finset.mem_filter.mp hp).2; exact_mod_cast (show M < qnorm p by omega)
      have h2le : (2 : ℝ) ^ (1 / ε) ≤ (qnorm p : ℝ) := (Nat.le_ceil _).trans hM.le
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (qnorm p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) h2le hε.le
    have hprod_rpow : ∀ T : Finset QGold,
        ∏ p ∈ T, (qnorm p : ℝ) ^ ε = ((∏ p ∈ T, qnorm p : ℕ) : ℝ) ^ ε := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert p U hpU ih =>
        rw [Finset.prod_insert hpU, Finset.prod_insert hpU, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
    calc ∏ p ∈ S2, ‖(1 : ℂ) - (qnorm p : ℂ) ^ (-s)‖
        ≤ ∏ p ∈ S2, (qnorm p : ℝ) ^ ε := by
          gcongr with p hp
          exact (hfac p (Finset.mem_filter.mp hp).1).trans (hgt p hp)
      _ = ((∏ p ∈ S2, qnorm p : ℕ) : ℝ) ^ ε := hprod_rpow S2
      _ ≤ (qnorm d : ℝ) ^ ε := by
            refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hε.le
            have hdvd : (∏ p ∈ S2, qnorm p) ∣ qnorm d := by
              rw [qnorm_eq_prod_qPrimeDivisors hd]
              calc (∏ p ∈ S2, qnorm p)
                  ∣ ∏ p ∈ S2, qnorm p ^ qVal d p :=
                    Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
                      dvd_pow_self _ ((qVal_pos_iff hd
                        ((mem_qPrimeDivisors hd).mp (Finset.mem_filter.mp hp).1).2.1).mpr
                        ((mem_qPrimeDivisors hd).mp (Finset.mem_filter.mp hp).1).2.2).ne'
                _ ∣ ∏ p ∈ qPrimeDivisors d, qnorm p ^ qVal d p :=
                    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
            exact_mod_cast Nat.le_of_dvd ((qnorm_pos_iff d).mpr hd) hdvd
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by dsimp [C]; positivity)

/-!
### Section 3: Analytic Continuation of `qLFunction χ m` to `Re(s) > 3/4` (and `Re(s) > 1/2` for `m=0, χ(ε)=1`)
-/

/-- Grössencharakter finite sum over primary elements of norm at most `N`. -/
def qDirSum {d : QGold} (χ : QChar d) (m : ℤ) (N : ℕ) : ℂ :=
  ∑ z ∈ qPrimaryBall N, psiChar χ m z

lemma qDirSum_eq_sum_qDirCoeff {d : QGold} (χ : QChar d) (m : ℤ) (N : ℕ) :
    qDirSum χ m N = ∑ n ∈ Finset.Icc 1 N, qDirCoeff χ m n :=
  sum_qPrimaryBall_eq_sum_norm N (psiChar χ m)

lemma norm_qDirSum_floor_le {d : QGold} (hd : d ≠ 0) {χ : QChar d} {m : ℤ}
    (hne : χ ≠ 1 ∨ m ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖qDirSum χ m ⌊t⌋₊‖ ≤
      1000 * ((qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2) ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ) := by
  calc ‖qDirSum χ m ⌊t⌋₊‖
      ≤ 1000 * ((qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2) ^ (1 / 4 : ℝ) * (⌊t⌋₊ : ℝ) ^ (3 / 4 : ℝ) :=
        norm_sum_qPrimaryBall_psi_le hd hne ⌊t⌋₊
    _ ≤ 1000 * ((qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2) ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le ht) (by norm_num))
          (by positivity)

lemma norm_qDirSum_zero_floor_le {d : QGold} (hd : d ≠ 0) {χ : QChar d}
    (hχ : χ ≠ 1) (heps : qCharEval χ epsUnit = 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖qDirSum χ 0 ⌊t⌋₊‖ ≤ 60 * Real.sqrt (qnorm d : ℝ) * t ^ (1 / 2 : ℝ) := by
  calc ‖qDirSum χ 0 ⌊t⌋₊‖
      ≤ 60 * Real.sqrt ((qnorm d : ℝ) * (⌊t⌋₊ : ℝ)) :=
        norm_sum_qPrimaryBall_psi_zero_le hd hχ heps ⌊t⌋₊
    _ = 60 * Real.sqrt (qnorm d : ℝ) * Real.sqrt (⌊t⌋₊ : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc]
    _ ≤ 60 * Real.sqrt (qnorm d : ℝ) * Real.sqrt t :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le ht)) (by positivity)
    _ = 60 * Real.sqrt (qnorm d : ℝ) * t ^ (1 / 2 : ℝ) := by
        congr 1; exact Real.sqrt_eq_rpow t

lemma measurable_qDirSum_floor {d : QGold} (χ : QChar d) (m : ℤ) :
    Measurable (fun t : ℝ => qDirSum χ m ⌊t⌋₊) :=
  (measurable_of_countable (fun N : ℕ => qDirSum χ m N)).comp Nat.measurable_floor

/-- Abel summation tail integral `∫_{u}^∞ qDirSum χ m ⌊t⌋₊ * t^{-(s+1)} dt`. -/
def qTail {d : QGold} (χ : QChar d) (m : ℤ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi u, qDirSum χ m ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))

/-- Analytic continuation of Hecke Grössencharakter L-function `L(s, χ, m)` for `(χ, m) ≠ (1, 0)`. -/
def qLFunction {d : QGold} (χ : QChar d) (m : ℤ) (s : ℂ) : ℂ :=
  s * qTail χ m 1 s

lemma qTail_integrable {d : QGold} (hd : d ≠ 0) {χ : QChar d} {m : ℤ}
    (hne : χ ≠ 1 ∨ m ≠ 0) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 3 / 4 < s.re) :
    IntegrableOn (fun t : ℝ => qDirSum χ m ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))) (Set.Ioi u) := by
  have hp : (3 / 4 : ℝ) - s.re - 1 < -1 := by linarith only [hs]
  let Q4 : ℝ := 1000 * ((qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2) ^ (1 / 4 : ℝ)
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu).const_mul Q4
  have hm_pow : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi u)) :=
    (integrableOn_Ioi_cpow_of_lt (by simp only [neg_re, add_re, one_re]; linarith only [hs]) hu).aestronglyMeasurable
  refine hi.mono' ((measurable_qDirSum_floor χ m).aestronglyMeasurable.restrict.mul hm_pow) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := hu.trans ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
  simp only [neg_re, add_re, one_re]
  calc ‖qDirSum χ m ⌊t⌋₊‖ * t ^ (-(s.re + 1))
      ≤ (Q4 * t ^ (3 / 4 : ℝ)) * t ^ (-(s.re + 1)) :=
        mul_le_mul_of_nonneg_right (norm_qDirSum_floor_le hd hne htpos.le)
          (Real.rpow_nonneg htpos.le _)
    _ = Q4 * t ^ ((3 / 4 : ℝ) - s.re - 1) := by
        rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring

lemma qTail_norm_le {d : QGold} (hd : d ≠ 0) {χ : QChar d} {m : ℤ}
    (hne : χ ≠ 1 ∨ m ≠ 0) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 3 / 4 < s.re) :
    ‖qTail χ m u s‖ ≤
      1000 * ((qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2) ^ (1 / 4 : ℝ) *
        u ^ ((3 / 4 : ℝ) - s.re) / (s.re - 3 / 4) := by
  have hp : (3 / 4 : ℝ) - s.re - 1 < -1 := by linarith only [hs]
  let Q4 : ℝ := 1000 * ((qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2) ^ (1 / 4 : ℝ)
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu).const_mul Q4
  calc ‖qTail χ m u s‖
      ≤ ∫ t in Set.Ioi u, Q4 * t ^ ((3 / 4 : ℝ) - s.re - 1) := by
        apply norm_integral_le_of_norm_le hi
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htpos : 0 < t := hu.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
        simp only [neg_re, add_re, one_re]
        calc ‖qDirSum χ m ⌊t⌋₊‖ * t ^ (-(s.re + 1))
            ≤ (Q4 * t ^ (3 / 4 : ℝ)) * t ^ (-(s.re + 1)) :=
              mul_le_mul_of_nonneg_right (norm_qDirSum_floor_le hd hne htpos.le)
                (Real.rpow_nonneg htpos.le _)
          _ = Q4 * t ^ ((3 / 4 : ℝ) - s.re - 1) := by
              rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring
    _ = Q4 * (-u ^ ((3 / 4 : ℝ) - s.re - 1 + 1) / ((3 / 4 : ℝ) - s.re - 1 + 1)) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hu]
    _ = Q4 * u ^ ((3 / 4 : ℝ) - s.re) / (s.re - 3 / 4) := by
        have h1 : (3 / 4 : ℝ) - s.re - 1 + 1 = (3 / 4 : ℝ) - s.re := by ring
        rw [h1]
        have hne1 : (3 / 4 : ℝ) - s.re ≠ 0 := by linarith only [hs]
        have hne2 : s.re - 3 / 4 ≠ 0 := by linarith only [hs]
        have hneg : -u ^ ((3 / 4 : ℝ) - s.re) / ((3 / 4 : ℝ) - s.re) =
            u ^ ((3 / 4 : ℝ) - s.re) / (s.re - 3 / 4) := by
          rw [div_eq_div_iff hne1 hne2]; ring
        rw [hneg]; ring

lemma qTail_eq_mellin {d : QGold} (χ : QChar d) (m : ℤ) {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    qTail χ m u s = mellin ((Set.Ioi u).indicator (fun t : ℝ => qDirSum χ m ⌊t⌋₊)) (-s) := by
  rw [mellin]
  simp_rw [← Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have he : Set.Ioi u ∩ Set.Ioi 0 = Set.Ioi u := Set.inter_eq_left.2 fun t ht => hu.trans_lt ht
  rw [he]
  unfold qTail
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2; ring

lemma qTail_differentiableAt {d : QGold} (hd : d ≠ 0) {χ : QChar d} {m : ℤ}
    (hne : χ ≠ 1 ∨ m ≠ 0) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 3 / 4 < s.re) :
    DifferentiableAt ℂ (qTail χ m u) s := by
  let B : ℝ → ℂ := (Set.Ioi u).indicator (fun t => qDirSum χ m ⌊t⌋₊)
  let Q4 : ℝ := 1000 * ((qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2) ^ (1 / 4 : ℝ)
  have hm : Measurable B := (measurable_qDirSum_floor χ m).indicator measurableSet_Ioi
  have hBbound : ∀ t : ℝ, 0 ≤ t → ‖B t‖ ≤ Q4 * t ^ (3 / 4 : ℝ) := by
    intro t ht
    by_cases htu : t ∈ Set.Ioi u
    · simp only [B, Set.indicator_of_mem htu]
      exact norm_qDirSum_floor_le hd hne ht
    · simp only [B, Set.indicator_of_notMem htu, norm_zero]
      exact mul_nonneg (by dsimp [Q4]; positivity) (Real.rpow_nonneg ht _)
  have hloc : LocallyIntegrableOn B (Set.Ioi 0) := by
    intro x hx
    have hmem : Set.Ioo (0 : ℝ) (x + 1) ∈ 𝓝[Set.Ioi 0] x :=
      nhdsWithin_le_nhds (Ioo_mem_nhds hx (by linarith only))
    refine ⟨Set.Ioo (0 : ℝ) (x + 1), hmem, ?_⟩
    have hconst : IntegrableOn (fun _ : ℝ => Q4 * (x + 1) ^ (3 / 4 : ℝ))
        (Set.Ioo (0 : ℝ) (x + 1)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hconst.mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 ≤ t := ht.1.le
    calc ‖B t‖ ≤ Q4 * t ^ (3 / 4 : ℝ) := hBbound t ht0
      _ ≤ Q4 * (x + 1) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 ht.2.le (by norm_num))
            (by dsimp [Q4]; positivity)
  have htop : B =O[atTop] (fun t : ℝ => t ^ (-(-(3 / 4 : ℝ)))) := by
    refine Asymptotics.isBigO_iff.2 ⟨Q4, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [neg_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht _)]
    exact hBbound t ht
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    refine Asymptotics.isBigO_iff.2 ⟨0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B, not_lt.2 ht.le]
  have hd_mel := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simp only [neg_re]; linarith only [hs] : (-s).re < -(3 / 4 : ℝ))
    hbot (by simp only [neg_re]; linarith only : -s.re - 1 < (-s).re)
  have heq : qTail χ m u = fun z => mellin B (-z) := funext (qTail_eq_mellin χ m hu.le)
  rw [heq]
  exact hd_mel.comp s differentiableAt_id.neg

lemma qLFunction_differentiableAt {d : QGold} (hd : d ≠ 0) {χ : QChar d} {m : ℤ}
    (hne : χ ≠ 1 ∨ m ≠ 0) {s : ℂ} (hs : 3 / 4 < s.re) :
    DifferentiableAt ℂ (qLFunction χ m) s :=
  differentiableAt_id.mul (qTail_differentiableAt hd hne zero_lt_one hs)

lemma qLFunction_analyticAt {d : QGold} (hd : d ≠ 0) {χ : QChar d} {m : ℤ}
    (hne : χ ≠ 1 ∨ m ≠ 0) {s : ℂ} (hs : 3 / 4 < s.re) :
    AnalyticAt ℂ (qLFunction χ m) s := by
  have hopen : IsOpen {z : ℂ | (3 / 4 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (qLFunction χ m) {z : ℂ | (3 / 4 : ℝ) < z.re} :=
    fun z hz => (qLFunction_differentiableAt hd hne hz).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hs)

set_option maxHeartbeats 600000 in
lemma qLFunction_eq_LSeries {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ)
    {s : ℂ} (hs : 1 < s.re) : qLFunction χ m s = LSeries (qDirCoeff χ m) s := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖qDirCoeff χ m k‖) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.2 ⟨60, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [Real.rpow_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    calc ∑ k ∈ Finset.Icc 1 n, ‖qDirCoeff χ m k‖
        ≤ ∑ k ∈ Finset.Icc 1 n, (qRepCount k : ℝ) :=
          Finset.sum_le_sum fun k _ => norm_qDirCoeff_le hd χ m k
      _ = ((qPrimaryBall n).card : ℝ) := by
          rw [card_qPrimaryBall_eq_sum_qRepCount, Nat.cast_sum]
      _ ≤ 60 * (n : ℝ) := card_qPrimaryBall_le_linear hn
  have hL := LSeries_eq_mul_integral' (qDirCoeff χ m) zero_le_one hs hO
  rw [hL]
  unfold qLFunction qTail
  refine congrArg (fun x => s * x) ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [qDirSum_eq_sum_qDirCoeff]

lemma qLFunction_cutoff {d : QGold} (hd : d ≠ 0) {χ : QChar d} {m : ℤ}
    (hne : χ ≠ 1 ∨ m ≠ 0) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 3 / 4 < s.re) :
    qLFunction χ m s = (∑ n ∈ Finset.Icc 1 N, qDirCoeff χ m n * (n : ℂ) ^ (-s)) -
      qDirSum χ m N * (N : ℂ) ^ (-s) + s * qTail χ m N s := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hi := qTail_integrable hd hne zero_lt_one hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hab := OAI.LargePrimeGaps.weighted_sum_abel (qDirCoeff_zero χ m) hN (by linarith only [hs])
  have hint : (∫ t in (1 : ℝ)..(N : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, qDirCoeff χ m n) * (t : ℂ) ^ (-(s + 1))) =
      qTail χ m 1 s - qTail χ m N s := by
    have hcongr : (∫ t in (1 : ℝ)..(N : ℝ),
        (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, qDirCoeff χ m n) * (t : ℂ) ^ (-(s + 1))) =
        ∫ t in (1 : ℝ)..(N : ℝ), qDirSum χ m ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)) :=
      intervalIntegral.integral_congr fun t _ => by rw [qDirSum_eq_sum_qDirCoeff]
    rw [hcongr, ← htail]
    rfl
  rw [hint, ← qDirSum_eq_sum_qDirCoeff] at hab
  unfold qLFunction
  linear_combination -hab

/-- Small-power convexity bound for `qLFunction χ m` near `Re(s) = 1` for ALL `(χ, m) ≠ (1, 0)`. -/
theorem qLFunction_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 8) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : QGold), d ≠ 0 → ∀ (χ : QChar d) (m : ℤ),
      (χ ≠ 1 ∨ m ≠ 0) → ∀ s : ℂ, 1 - ε ≤ s.re →
        ‖qLFunction χ m s‖ ≤
          K * ((qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2 * (‖s‖ + 2) ^ 4) ^ (2 * ε) := by
  have hsumm : Summable (fun n : ℕ => (qRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)) := by
    have hL := (LSeriesSummable_qRepCount (s := ((1 + ε : ℝ) : ℂ)) (by simp; linarith only [hε])).norm
    refine hL.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [qRepCount_zero]
    · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast]
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos, Complex.ofReal_re,
        div_eq_mul_inv, ← Real.rpow_neg hnpos.le]
      congr 2; ring
  let Sε : ℝ := ∑' n : ℕ, (qRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)
  have hSε : 0 ≤ Sε := tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let K₀ : ℝ := Sε + 9000
  have hK₀ : 0 < K₀ := by dsimp [K₀]; linarith only [hSε]
  refine ⟨K₀ * (2 : ℝ) ^ (2 * ε), by positivity, fun d hd χ m hne s hs => ?_⟩
  have hd1 : (1 : ℝ) ≤ qnorm d := by exact_mod_cast (qnorm_pos_iff d).mpr hd
  let Q : ℝ := (qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2
  have hQ1 : 1 ≤ Q := by
    dsimp [Q]
    have hm1 : 1 ≤ ((|m| : ℝ) + 1) ^ 2 := by nlinarith only [abs_nonneg (m : ℝ)]
    nlinarith only [hd1, hm1]
  have hQpos : 0 < Q := by linarith only [hQ1]
  let B : ℝ := Q * (‖s‖ + 2) ^ 4
  have hB : 16 ≤ B := by
    dsimp [B]
    have h2 : 2 ≤ ‖s‖ + 2 := by linarith only [norm_nonneg s]
    have h4 : (16 : ℝ) ≤ (‖s‖ + 2) ^ 4 := by
      have : (2 : ℝ) ^ 4 ≤ (‖s‖ + 2) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
      norm_num at this; exact this
    nlinarith only [hQ1, h4]
  have hBpos : 0 < B := by linarith only [hB]
  let N : ℕ := ⌈B⌉₊
  have hBN : B ≤ (N : ℝ) := Nat.le_ceil B
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith only [hB, hBN])
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNP : (0 : ℝ) < (N : ℝ) := by linarith only [hNR]
  have hN2 : (N : ℝ) ≤ 2 * B := by
    have hlt : (N : ℝ) < B + 1 := Nat.ceil_lt_add_one hBpos.le
    linarith only [hlt, hB]
  have hs_34 : 3 / 4 < s.re := by linarith only [hs, hε1]
  have hs_eighth : 1 / 8 ≤ s.re - 3 / 4 := by linarith only [hs, hε1]
  rw [qLFunction_cutoff hd hne hN1 hs_34]
  -- Term 1: finite sum bound
  have hterm1 : ‖∑ n ∈ Finset.Icc 1 N, qDirCoeff χ m n * (n : ℂ) ^ (-s)‖ ≤ Sε * (N : ℝ) ^ (2 * ε) := by
    calc ‖∑ n ∈ Finset.Icc 1 N, qDirCoeff χ m n * (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖qDirCoeff χ m n * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ((qRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)) * (N : ℝ) ^ (2 * ε) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
          have hn0 : (0 : ℝ) < n := by linarith only [hn1]
          rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0,
            Complex.neg_re]
          calc ‖qDirCoeff χ m n‖ * (n : ℝ) ^ (-s.re)
              ≤ (qRepCount n : ℝ) * (n : ℝ) ^ (-s.re) :=
                mul_le_mul_of_nonneg_right (norm_qDirCoeff_le hd χ m n) (Real.rpow_nonneg hn0.le _)
            _ ≤ (qRepCount n : ℝ) * (n : ℝ) ^ (-1 + ε) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hs])) (Nat.cast_nonneg _)
            _ = ((qRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)) * (n : ℝ) ^ (2 * ε) := by
                rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; ring
            _ ≤ ((qRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)) * (N : ℝ) ^ (2 * ε) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity))
                  (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hn0.le _))
      _ = (∑ n ∈ Finset.Icc 1 N, (qRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)) * (N : ℝ) ^ (2 * ε) := by
          rw [Finset.sum_mul]
      _ ≤ Sε * (N : ℝ) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_right
            (hsumm.sum_le_tsum _ fun n _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            (Real.rpow_nonneg hNP.le _)
  -- Term 2: boundary term
  have hQ_le_N : Q ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (‖s‖ + 2) ^ 4 := by
      have : (1 : ℝ) ≤ ‖s‖ + 2 := by linarith only [norm_nonneg s]
      exact one_le_pow₀ this
    have : Q ≤ B := by dsimp [B]; nlinarith only [hQ1, h1]
    exact this.trans hBN
  have hterm2 : ‖qDirSum χ m N * (N : ℂ) ^ (-s)‖ ≤ 1000 * (N : ℝ) ^ (2 * ε) := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNP, Complex.neg_re]
    have h1 := norm_qDirSum_floor_le hd hne hNP.le
    rw [Nat.floor_natCast] at h1
    have hQ4 : Q ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hQpos.le hQ_le_N (by norm_num)
    calc ‖qDirSum χ m N‖ * (N : ℝ) ^ (-s.re)
        ≤ (1000 * Q ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) * (N : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNP.le _)
      _ ≤ (1000 * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) * (N : ℝ) ^ (-s.re) := by gcongr
      _ = 1000 * (N : ℝ) ^ (1 - s.re) := by
          rw [mul_assoc 1000, mul_assoc 1000, ← Real.rpow_add hNP, ← Real.rpow_add hNP]
          congr 2; ring
      _ ≤ 1000 * (N : ℝ) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNR (by linarith only [hs, hε]))
            (by norm_num)
  -- Term 3: tail term
  have hterm3 : ‖s * qTail χ m N s‖ ≤ 8000 * (N : ℝ) ^ (2 * ε) := by
    rw [norm_mul]
    have htl := qTail_norm_le hd hne hNP hs_34
    have hs_Q4 : ‖s‖ * Q ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h4 : (‖s‖ * Q ^ (1 / 4 : ℝ)) ^ 4 ≤ (N : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (Q ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hQpos.le]
        norm_num
        have hsn4 : ‖s‖ ^ 4 ≤ (‖s‖ + 2) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg s) (by linarith only) 4
        have : ‖s‖ ^ 4 * Q ≤ B := by
          dsimp [B]; rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsn4 hQpos.le
        exact this.trans hBN
      have hnn : 0 ≤ ‖s‖ * Q ^ (1 / 4 : ℝ) := by positivity
      calc ‖s‖ * Q ^ (1 / 4 : ℝ)
          = ((‖s‖ * Q ^ (1 / 4 : ℝ)) ^ 4) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn]; norm_num
        _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
    have hdiv8 : 1 / (s.re - 3 / 4) ≤ 8 := by
      rw [div_le_iff₀ (by linarith only [hs_eighth])]
      linarith only [hs_eighth]
    calc ‖s‖ * ‖qTail χ m N s‖
        ≤ ‖s‖ * (1000 * Q ^ (1 / 4 : ℝ) * (N : ℝ) ^ ((3 / 4 : ℝ) - s.re) / (s.re - 3 / 4)) :=
          mul_le_mul_of_nonneg_left htl (norm_nonneg s)
      _ = 1000 * (‖s‖ * Q ^ (1 / 4 : ℝ)) * (N : ℝ) ^ ((3 / 4 : ℝ) - s.re) * (1 / (s.re - 3 / 4)) := by ring
      _ ≤ 1000 * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ ((3 / 4 : ℝ) - s.re) * 8 := by
          have hnn1 : 0 ≤ (N : ℝ) ^ ((3 / 4 : ℝ) - s.re) := Real.rpow_nonneg hNP.le _
          have hnn2 : 0 ≤ 1 / (s.re - 3 / 4) := by positivity
          have ha := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs_Q4 (by norm_num : (0 : ℝ) ≤ 1000)) hnn1
          exact mul_le_mul ha hdiv8 hnn2 (by positivity)
      _ = 8000 * (N : ℝ) ^ (1 - s.re) := by
          rw [show 1000 * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ ((3 / 4 : ℝ) - s.re) * 8 =
            8000 * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ ((3 / 4 : ℝ) - s.re)) by ring,
            ← Real.rpow_add hNP]
          congr 2; ring
      _ ≤ 8000 * (N : ℝ) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNR (by linarith only [hs, hε]))
            (by norm_num)
  calc ‖(∑ n ∈ Finset.Icc 1 N, qDirCoeff χ m n * (n : ℂ) ^ (-s)) -
          qDirSum χ m N * (N : ℂ) ^ (-s) + s * qTail χ m N s‖
      ≤ ‖(∑ n ∈ Finset.Icc 1 N, qDirCoeff χ m n * (n : ℂ) ^ (-s)) -
          qDirSum χ m N * (N : ℂ) ^ (-s)‖ + ‖s * qTail χ m N s‖ := norm_add_le _ _
    _ ≤ (‖∑ n ∈ Finset.Icc 1 N, qDirCoeff χ m n * (n : ℂ) ^ (-s)‖ +
          ‖qDirSum χ m N * (N : ℂ) ^ (-s)‖) + ‖s * qTail χ m N s‖ :=
        (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (Sε * (N : ℝ) ^ (2 * ε) + 1000 * (N : ℝ) ^ (2 * ε)) + 8000 * (N : ℝ) ^ (2 * ε) := by
        linarith only [hterm1, hterm2, hterm3]
    _ = K₀ * (N : ℝ) ^ (2 * ε) := by dsimp [K₀]; ring
    _ ≤ K₀ * (2 * B) ^ (2 * ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hNP.le hN2 (by positivity)) hK₀.le
    _ = K₀ * (2 : ℝ) ^ (2 * ε) * B ^ (2 * ε) := by
        rw [Real.mul_rpow (by norm_num) hBpos.le]; ring

/-- Cauchy derivative bound for `deriv (qLFunction χ m)` near `Re(s) = 1`. -/
theorem deriv_qLFunction_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 8) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : QGold), d ≠ 0 → ∀ (χ : QChar d) (m : ℤ),
      (χ ≠ 1 ∨ m ≠ 0) → ∀ s : ℂ, 1 - ε / 2 ≤ s.re →
        ‖deriv (qLFunction χ m) s‖ ≤
          K * ((qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2 * (‖s‖ + 2) ^ 4) ^ (2 * ε) := by
  obtain ⟨K, hK, hb⟩ := qLFunction_norm_small_power hε hε1
  refine ⟨K * (16 : ℝ) ^ (2 * ε) / (ε / 2), by positivity, fun d hd χ m hne s hs => ?_⟩
  have hε2 : 0 < ε / 2 := by positivity
  have hre : ∀ z : ℂ, dist z s ≤ ε / 2 → 1 - ε ≤ z.re := by
    intro z hz
    have hd := Complex.re_le_norm (s - z)
    rw [Complex.sub_re, ← dist_eq_norm, dist_comm] at hd
    linarith only [hd, hz, hs]
  have hdiff : DiffContOnCl ℂ (qLFunction χ m) (Metric.ball s (ε / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hε2.ne']
    intro z hz
    have hzr := hre z (Metric.mem_closedBall.mp hz)
    exact (qLFunction_differentiableAt hd hne (by linarith only [hzr, hε1])).differentiableWithinAt
  let Q : ℝ := (qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2
  have hQ_nn : 0 ≤ Q := by dsimp [Q]; positivity
  have hbnd : ∀ z ∈ Metric.sphere s (ε / 2),
      ‖qLFunction χ m z‖ ≤ K * (16 : ℝ) ^ (2 * ε) * (Q * (‖s‖ + 2) ^ 4) ^ (2 * ε) := by
    intro z hz
    have hdist := Metric.mem_sphere.mp hz
    have hzr := hre z hdist.le
    have hnorm : ‖z‖ + 2 ≤ 2 * (‖s‖ + 2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z - s) s
      rw [hdist] at this
      linarith only [this, hε1, norm_nonneg s]
    have hpow4 : (‖z‖ + 2) ^ 4 ≤ 16 * (‖s‖ + 2) ^ 4 := by
      have h1 : (‖z‖ + 2) ^ 4 ≤ (2 * (‖s‖ + 2)) ^ 4 :=
        pow_le_pow_left₀ (by linarith only [norm_nonneg z]) hnorm 4
      linarith only [h1, show (2 * (‖s‖ + 2)) ^ 4 = 16 * (‖s‖ + 2) ^ 4 by ring]
    have hmul : Q * (‖z‖ + 2) ^ 4 ≤ 16 * (Q * (‖s‖ + 2) ^ 4) := by
      have := mul_le_mul_of_nonneg_left hpow4 hQ_nn
      linarith only [this]
    calc ‖qLFunction χ m z‖
        ≤ K * (Q * (‖z‖ + 2) ^ 4) ^ (2 * ε) := hb d hd χ m hne z hzr
      _ ≤ K * (16 * (Q * (‖s‖ + 2) ^ 4)) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmul (by positivity)) hK.le
      _ = K * (16 : ℝ) ^ (2 * ε) * (Q * (‖s‖ + 2) ^ 4) ^ (2 * ε) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hdiff hbnd
  convert hder using 1
  ring

/-!
### Section 4: Extension to `Re(s) > 1/2` and Reality Properties for `m = 0, χ(epsUnit) = 1`
-/

lemma qTail_integrable_half {d : QGold} (hd : d ≠ 0) {χ : QChar d}
    (hχ : χ ≠ 1) (heps : qCharEval χ epsUnit = 1) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 / 2 < s.re) :
    IntegrableOn (fun t : ℝ => qDirSum χ 0 ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))) (Set.Ioi u) := by
  have hp : (1 / 2 : ℝ) - s.re - 1 < -1 := by linarith only [hs]
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu).const_mul (60 * Real.sqrt (qnorm d : ℝ))
  have hm_pow : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi u)) :=
    (integrableOn_Ioi_cpow_of_lt (by simp only [neg_re, add_re, one_re]; linarith only [hs]) hu).aestronglyMeasurable
  refine hi.mono' ((measurable_qDirSum_floor χ 0).aestronglyMeasurable.restrict.mul hm_pow) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := hu.trans ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
  simp only [neg_re, add_re, one_re]
  calc ‖qDirSum χ 0 ⌊t⌋₊‖ * t ^ (-(s.re + 1))
      ≤ (60 * Real.sqrt (qnorm d : ℝ) * t ^ (1 / 2 : ℝ)) * t ^ (-(s.re + 1)) :=
        mul_le_mul_of_nonneg_right (norm_qDirSum_zero_floor_le hd hχ heps htpos.le)
          (Real.rpow_nonneg htpos.le _)
    _ = 60 * Real.sqrt (qnorm d : ℝ) * t ^ ((1 / 2 : ℝ) - s.re - 1) := by
        rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring

lemma qTail_norm_le_half {d : QGold} (hd : d ≠ 0) {χ : QChar d}
    (hχ : χ ≠ 1) (heps : qCharEval χ epsUnit = 1) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖qTail χ 0 u s‖ ≤ 60 * Real.sqrt (qnorm d : ℝ) * u ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2) := by
  have hp : (1 / 2 : ℝ) - s.re - 1 < -1 := by linarith only [hs]
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu).const_mul (60 * Real.sqrt (qnorm d : ℝ))
  calc ‖qTail χ 0 u s‖
      ≤ ∫ t in Set.Ioi u, 60 * Real.sqrt (qnorm d : ℝ) * t ^ ((1 / 2 : ℝ) - s.re - 1) := by
        apply norm_integral_le_of_norm_le hi
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htpos : 0 < t := hu.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
        simp only [neg_re, add_re, one_re]
        calc ‖qDirSum χ 0 ⌊t⌋₊‖ * t ^ (-(s.re + 1))
            ≤ (60 * Real.sqrt (qnorm d : ℝ) * t ^ (1 / 2 : ℝ)) * t ^ (-(s.re + 1)) :=
              mul_le_mul_of_nonneg_right (norm_qDirSum_zero_floor_le hd hχ heps htpos.le)
                (Real.rpow_nonneg htpos.le _)
          _ = 60 * Real.sqrt (qnorm d : ℝ) * t ^ ((1 / 2 : ℝ) - s.re - 1) := by
              rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring
    _ = 60 * Real.sqrt (qnorm d : ℝ) * (-u ^ ((1 / 2 : ℝ) - s.re - 1 + 1) /
          ((1 / 2 : ℝ) - s.re - 1 + 1)) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hu]
    _ = 60 * Real.sqrt (qnorm d : ℝ) * u ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2) := by
        have h1 : (1 / 2 : ℝ) - s.re - 1 + 1 = (1 / 2 : ℝ) - s.re := by ring
        rw [h1]
        have hne1 : (1 / 2 : ℝ) - s.re ≠ 0 := by linarith only [hs]
        have hne2 : s.re - 1 / 2 ≠ 0 := by linarith only [hs]
        have hneg : -u ^ ((1 / 2 : ℝ) - s.re) / ((1 / 2 : ℝ) - s.re) =
            u ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2) := by
          rw [div_eq_div_iff hne1 hne2]; ring
        rw [hneg]; ring

lemma qTail_differentiableAt_half {d : QGold} (hd : d ≠ 0) {χ : QChar d}
    (hχ : χ ≠ 1) (heps : qCharEval χ epsUnit = 1) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (qTail χ 0 u) s := by
  let B : ℝ → ℂ := (Set.Ioi u).indicator (fun t => qDirSum χ 0 ⌊t⌋₊)
  have hm : Measurable B := (measurable_qDirSum_floor χ 0).indicator measurableSet_Ioi
  have hBbound : ∀ t : ℝ, 0 ≤ t → ‖B t‖ ≤ 60 * Real.sqrt (qnorm d : ℝ) * t ^ (1 / 2 : ℝ) := by
    intro t ht
    by_cases htu : t ∈ Set.Ioi u
    · simp only [B, Set.indicator_of_mem htu]
      exact norm_qDirSum_zero_floor_le hd hχ heps ht
    · simp only [B, Set.indicator_of_notMem htu, norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.rpow_nonneg ht _)
  have hloc : LocallyIntegrableOn B (Set.Ioi 0) := by
    intro x hx
    have hmem : Set.Ioo (0 : ℝ) (x + 1) ∈ 𝓝[Set.Ioi 0] x :=
      nhdsWithin_le_nhds (Ioo_mem_nhds hx (by linarith only))
    refine ⟨Set.Ioo (0 : ℝ) (x + 1), hmem, ?_⟩
    have hconst : IntegrableOn (fun _ : ℝ => 60 * Real.sqrt (qnorm d : ℝ) * (x + 1) ^ (1 / 2 : ℝ))
        (Set.Ioo (0 : ℝ) (x + 1)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hconst.mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 ≤ t := ht.1.le
    calc ‖B t‖ ≤ 60 * Real.sqrt (qnorm d : ℝ) * t ^ (1 / 2 : ℝ) := hBbound t ht0
      _ ≤ 60 * Real.sqrt (qnorm d : ℝ) * (x + 1) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 ht.2.le (by norm_num))
            (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have htop : B =O[atTop] (fun t : ℝ => t ^ (-(-(1 / 2 : ℝ)))) := by
    refine Asymptotics.isBigO_iff.2 ⟨60 * Real.sqrt (qnorm d : ℝ), ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [neg_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht _)]
    exact hBbound t ht
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    refine Asymptotics.isBigO_iff.2 ⟨0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B, not_lt.2 ht.le]
  have hd_mel := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simp only [neg_re]; linarith only [hs] : (-s).re < -(1 / 2 : ℝ))
    hbot (by simp only [neg_re]; linarith only : -s.re - 1 < (-s).re)
  have heq : qTail χ 0 u = fun z => mellin B (-z) := funext (qTail_eq_mellin χ 0 hu.le)
  rw [heq]
  exact hd_mel.comp s differentiableAt_id.neg

lemma qLFunction_differentiableAt_half {d : QGold} (hd : d ≠ 0) {χ : QChar d}
    (hχ : χ ≠ 1) (heps : qCharEval χ epsUnit = 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (qLFunction χ 0) s :=
  differentiableAt_id.mul (qTail_differentiableAt_half hd hχ heps zero_lt_one hs)

lemma qLFunction_analyticAt_half {d : QGold} (hd : d ≠ 0) {χ : QChar d}
    (hχ : χ ≠ 1) (heps : qCharEval χ epsUnit = 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    AnalyticAt ℂ (qLFunction χ 0) s := by
  have hopen : IsOpen {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (qLFunction χ 0) {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    fun z hz => (qLFunction_differentiableAt_half hd hχ heps hz).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hs)

/-- Uniform disk bound on `Metric.closedBall 2 (11 / 8)` (where `Re(s) ≥ 5 / 8 > 1 / 2`). -/
theorem qLFunction_norm_closedBall {d : QGold} (hd : d ≠ 0) {χ : QChar d}
    (hχ : χ ≠ 1) (heps : qCharEval χ epsUnit = 1)
    {s : ℂ} (hs : s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ)) :
    ‖qLFunction χ 0 s‖ ≤ 1920 * Real.sqrt (qnorm d : ℝ) := by
  have hdist : ‖s - 2‖ ≤ 11 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
  have hsre : 5 / 8 ≤ s.re := by
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev] at h
    simp only [Complex.re_ofNat] at h
    linarith only [h, hdist]
  have hsnorm : ‖s‖ ≤ 4 := by
    have h := norm_add_le (s - 2) 2
    rw [sub_add_cancel] at h
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith only [h, hdist, h2]
  unfold qLFunction
  rw [norm_mul]
  have htl := qTail_norm_le_half hd hχ heps zero_lt_one (s := s) (by linarith only [hsre])
  rw [Real.one_rpow, mul_one] at htl
  have hdiv8 : 1 / (s.re - 1 / 2) ≤ 8 := by
    rw [div_le_iff₀ (by linarith only [hsre])]
    linarith only [hsre]
  calc ‖s‖ * ‖qTail χ 0 1 s‖
      ≤ 4 * (60 * Real.sqrt (qnorm d : ℝ) / (s.re - 1 / 2)) :=
        mul_le_mul hsnorm htl (norm_nonneg _) (by norm_num)
    _ = 240 * Real.sqrt (qnorm d : ℝ) * (1 / (s.re - 1 / 2)) := by ring
    _ ≤ 240 * Real.sqrt (qnorm d : ℝ) * 8 := mul_le_mul_of_nonneg_left hdiv8 (by positivity)
    _ = 1920 * Real.sqrt (qnorm d : ℝ) := by ring

/-- Quadratic characters take real values (`0, ±1`). -/
lemma qCharEval_im_zero_of_quadratic {d : QGold} {χ : QChar d}
    (hχ2 : χ ^ 2 = 1) (z : QGold) : (qCharEval χ z).im = 0 := by
  unfold qCharEval
  rcases MulChar.isQuadratic_iff_sq_eq_one.2 hχ2 (qModMk d z) with h | h | h <;> simp [h]

/-- For real `x > 1/2` and quadratic `χ ≠ 1` with `χ(epsUnit) = 1`, `qLFunction χ 0 x` is real. -/
lemma qLFunction_im_zero_of_quadratic {d : QGold} (hd : d ≠ 0) {χ : QChar d}
    (hχ : χ ≠ 1) (heps : qCharEval χ epsUnit = 1) (hχ2 : χ ^ 2 = 1)
    {x : ℝ} (hx : 1 / 2 < x) :
    (qLFunction χ 0 (x : ℂ)).im = 0 := by
  have hi := qTail_integrable_half hd hχ heps zero_lt_one (s := (x : ℂ)) (by simpa using hx)
  have htail_im : (qTail χ 0 1 (x : ℂ)).im = 0 := by
    unfold qTail
    change RCLike.im (∫ t in Set.Ioi (1 : ℝ), qDirSum χ 0 ⌊t⌋₊ * (t : ℂ) ^ (-((x : ℂ) + 1))) = 0
    rw [← integral_im hi]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : ((t : ℂ) ^ (-((x : ℂ) + 1))).im = 0 := by
      rw [show -((x : ℂ) + 1) = ((-(x + 1) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (zero_lt_one.trans ht).le, Complex.ofReal_im]
    have hs_im : (qDirSum χ 0 ⌊t⌋₊).im = 0 := by
      unfold qDirSum
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [psiChar_zero_of_eps_one hd heps (mem_qPrimaryBall.mp hz).1.isTP]
      exact qCharEval_im_zero_of_quadratic hχ2 z
    change (qDirSum χ 0 ⌊t⌋₊ * (t : ℂ) ^ (-((x : ℂ) + 1))).im = 0
    rw [Complex.mul_im, hp, hs_im, mul_zero, zero_mul, add_zero]
  unfold qLFunction
  simp [Complex.mul_im, htail_im]

/-- For real `x > 1` and quadratic `χ` with `χ(epsUnit) = 1`, `(qLFunction χ 0 x).re > 0`. -/
lemma qLFunction_re_pos_of_one_lt {d : QGold} (hd : d ≠ 0) {χ : QChar d}
    (heps : qCharEval χ epsUnit = 1) (hχ2 : χ ^ 2 = 1) {x : ℝ} (hx : 1 < x) :
    0 < (qLFunction χ 0 (x : ℂ)).re := by
  rw [qLFunction_eq_LSeries hd χ 0 (by simpa using hx),
    LSeries_qDirCoeff_eq_exp_qLogCoeff hd χ 0 (by simpa using hx)]
  have him : (LSeries (qLogCoeff χ 0) (x : ℂ)).im = 0 := by
    have hs := LSeriesSummable_qLogCoeff hd χ 0 (s := (x : ℂ)) (by simpa using hx)
    rw [LSeries, Complex.im_tsum hs]
    have hzero : ∀ n : ℕ, (LSeries.term (qLogCoeff χ 0) (x : ℂ) n).im = 0 := by
      intro n
      by_cases hn1 : n ≤ 1
      · interval_cases n <;> simp [LSeries.term, qLogCoeff]
      have hn0 : n ≠ 0 := by omega
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      simp only [LSeries.term_of_ne_zero hn0, qLogCoeff, ite_eq_right hn1]
      have hcoeff_im : (qPrimeCoeff χ 0 n).im = 0 := by
        unfold qPrimeCoeff
        rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun z hz => ?_
        rw [psiChar_zero_of_eps_one hd heps (mem_qPrimaryNormSet.mp hz).1.isTP,
          Complex.mul_im, Complex.ofReal_im, zero_mul, qCharEval_im_zero_of_quadratic hχ2 z,
          mul_zero, add_zero]
      have hpow : (n : ℂ) ^ (x : ℂ) = (((n : ℝ) ^ x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnpos.le]
      have hreal : qPrimeCoeff χ 0 n = ((qPrimeCoeff χ 0 n).re : ℂ) :=
        Complex.ext rfl (by simp [hcoeff_im])
      rw [hreal, hpow, ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_im]
    simp_rw [hzero]
    simp
  rw [Complex.exp_re, him, Real.cos_zero, mul_one]
  exact Real.exp_pos _

end

end QGold2Mitsui
