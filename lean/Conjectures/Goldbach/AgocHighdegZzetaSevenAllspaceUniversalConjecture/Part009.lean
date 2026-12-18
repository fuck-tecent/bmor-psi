import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Hecke
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SWDefs
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.HeckeAnalytic
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.LatticePlan
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CharIdeal
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.FiniteChars
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CycloPNT
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Siegel1

-- OneException
section
/-!
# A common-modulus prime ideal estimate with one possible exception

The main entry points are Seven.rayWindow_eventually,
Seven.ray_select and Seven.PrimeScale.ray_psi.  We need
no primitivity convention because all rays have the same modulus.
The constants in the Riesz bound retain the differentiation order.
-/

section
/- Positivity for a pair at the same modulus. Uses the Euler expansion from
   CMGold.Hecke and the local positivity argument of CMGold.RealRay in
   AntCycloOddPrimePidMitsuiTernary.Siegel2. Here the rays need not be
   primitive and can have equal conductor. -/

open NumberField CMGold
open scoped Classical
noncomputable section
namespace Seven

variable {K : Type} [Field K]

abbrev IdealChar (K : Type) [Field K] := Ideal (𝓞 K) →*₀ ℂ

def realIdeal (ξ : IdealChar K) : Prop :=
  ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1

lemma realIdeal.norm_le {ξ : IdealChar K} (hx : realIdeal ξ) (I : Ideal (𝓞 K)) :
    ‖ξ I‖ ≤ 1 := by
  rcases hx I with h | h | h <;> simp [h]

lemma realIdeal.mul {ξ ψ : IdealChar K} (hx : realIdeal ξ) (hy : realIdeal ψ) :
    realIdeal (ξ * ψ) := by
  intro I
  change ξ I * ψ I = 0 ∨ ξ I * ψ I = 1 ∨ ξ I * ψ I = -1
  rcases hx I with h | h | h <;> rcases hy I with g | g | g <;> simp [h,g]

lemma realIdeal.local_nonneg {ξ : IdealChar K} (hx : realIdeal ξ) (I : Ideal (𝓞 K)) :
    0 ≤ (1 + ξ I).re ∧ (1 + ξ I).im = 0 := by
  rcases hx I with h | h | h <;> simp [h]

variable [NumberField K]

def pairLogs (ξ ψ : IdealChar K) : ℕ → ℂ :=
  qLogCoeff (idealOne K) + qLogCoeff ξ + qLogCoeff ψ + qLogCoeff (ξ * ψ)

private lemma pairLogs_nonneg {ξ ψ : IdealChar K} (hx : realIdeal ξ)
    (hy : realIdeal ψ) (n : ℕ) : 0 ≤ (pairLogs ξ ψ n).re := by
  by_cases hn : n ≤ 1
  · simp [pairLogs, qLogCoeff, hn]
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  simp only [pairLogs, Pi.add_apply, qLogCoeff, ite_eq_right hn, qPrimeCoeff,
    ← add_div, ← Finset.sum_add_distrib]
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, Complex.re_sum]
  apply mul_nonneg (by positivity)
  refine Finset.sum_nonneg fun I hI => ?_
  rw [idealOne_apply (mem_idealLayer.mp hI).1, ← mul_add, ← mul_add, ← mul_add,
    Complex.re_ofReal_mul]
  apply mul_nonneg (vm_nonneg I)
  change 0 ≤ (1 + ξ I + ψ I + ξ I * ψ I).re
  rw [show 1 + ξ I + ψ I + ξ I * ψ I = (1 + ξ I) * (1 + ψ I) by ring,
    Complex.mul_re, (hx.local_nonneg I).2, zero_mul, sub_zero]
  exact mul_nonneg (hx.local_nonneg I).1 (hy.local_nonneg I).1

theorem pair_euler_lower {ξ ψ : IdealChar K} (hx : realIdeal ξ) (hy : realIdeal ψ)
    {σ : ℝ} (hs : 1 < σ) :
    1 ≤ ‖LSeries (qDirCoeff (idealOne K)) (σ : ℂ)‖ *
        ‖LSeries (qDirCoeff ξ) (σ : ℂ)‖ *
        ‖LSeries (qDirCoeff ψ) (σ : ℂ)‖ *
        ‖LSeries (qDirCoeff (ξ * ψ)) (σ : ℂ)‖ := by
  have hr : 1 < (σ : ℂ).re := hs
  have h0 := LSeriesSummable_qLogCoeff (norm_idealOne_le_one (K := K)) hr
  have h1 := LSeriesSummable_qLogCoeff hx.norm_le hr
  have h2 := LSeriesSummable_qLogCoeff hy.norm_le hr
  have h3 := LSeriesSummable_qLogCoeff (hx.mul hy).norm_le hr
  have hsum : LSeriesSummable (pairLogs ξ ψ) (σ : ℂ) :=
    ((h0.add h1).add h2).add h3
  rw [← norm_mul, ← norm_mul, ← norm_mul,
    LSeries_qDirCoeff_eq_exp_qLogCoeff (norm_idealOne_le_one (K := K)) hr,
    LSeries_qDirCoeff_eq_exp_qLogCoeff hx.norm_le hr,
    LSeries_qDirCoeff_eq_exp_qLogCoeff hy.norm_le hr,
    LSeries_qDirCoeff_eq_exp_qLogCoeff (hx.mul hy).norm_le hr,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← LSeries_add h0 h1, ← LSeries_add (h0.add h1) h2,
    ← LSeries_add ((h0.add h1).add h2) h3, Complex.norm_exp]
  apply Real.one_le_exp_iff.mpr
  change 0 ≤ (LSeries (pairLogs ξ ψ) (σ : ℂ)).re
  rw [LSeries, Complex.re_tsum hsum]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  rw [LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow (Nat.cast_nonneg n), div_eq_mul_inv, ← Complex.ofReal_inv,
    mul_comm, Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) (pairLogs_nonneg hx hy n)

/-- The product of distinct quadratic characters at a common modulus is
    nonprincipal. Its ideal character therefore has the original bound. -/
theorem rayBound_product {δ C : ℝ} {M : ℕ} (hr : RayBound K δ C M)
    {d : 𝓞 K} (hd : d ≠ 0)
    {χ χ' : QChar d} (hχ : χ ^ 2 = 1) (hχ' : χ' ^ 2 = 1) (hne : χ ≠ χ')
    {ξ ψ : IdealChar K} (hx : ∀ z, z ≠ 0 → ξ (spanI z) = qCharEval χ z)
    (hy : ∀ z, z ≠ 0 → ψ (spanI z) = qCharEval χ' z) :
    DirBound (ξ * ψ) δ (C * (nrm d : ℝ)^M) := by
  apply hr hd (χ * χ')
  · intro h
    apply hne
    calc
      χ = χ * (χ' * χ') := by rw [← sq, hχ', mul_one]
      _ = χ' := by rw [← mul_assoc, h, one_mul]
  · rw [mul_pow, hχ, hχ', one_mul]
  · intro z hz
    change ξ (spanI z) * ψ (spanI z) = (χ * χ') (qModMk d z)
    rw [hx z hz, hy z hz, MulChar.mul_apply]
    rfl

omit [NumberField K] in
theorem realIdeal_of_quadratic [IsPrincipalIdealRing (𝓞 K)]
    {d : 𝓞 K} {χ : QChar d} (hχ : χ ^ 2 = 1)
    {ξ : IdealChar K} (hx : ∀ z, z ≠ 0 → ξ (spanI z) = qCharEval χ z) :
    realIdeal ξ := by
  intro I
  by_cases h : I = 0
  · exact Or.inl (by rw [h, map_zero])
  obtain ⟨z, hz⟩ := IsPrincipalIdealRing.principal I
  have he : I = spanI z := hz
  have hn : z ≠ 0 := fun h0 => h (he.trans (spanI_eq_zero.mpr h0))
  rw [he, hx z hn]
  exact MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (qModMk d z)

end Seven
end
end

section
/- Quantitative estimates on an inverse logarithmic strip. Based on the
   cut-off and the Cauchy estimate of CMGold.HeckeAnalytic (in turn adapted
   from zc635, QGold5HeckeL2, Apache-2.0). All constants are uniform in
   the character and the height. -/

open NumberField CMGold Filter Topology Complex
open scoped Classical
noncomputable section
namespace Seven

variable {K : Type} [Field K] [NumberField K]
variable {ξ : Ideal (𝓞 K) →*₀ ℂ}
variable {A B D δ : ℝ}

def PoleControl (K : Type) [Field K] [NumberField K] (A : ℝ) : Prop :=
  ∀ B : ℝ, A ≤ B → ‖dedekindZeta K ((1 + 1 / B : ℝ) : ℂ)‖ ≤ A * B

lemma exists_poleControl (K : Type) [Field K] [NumberField K] :
    ∃ A : ℝ, 1 ≤ A ∧ PoleControl K A := by
  let C := ‖(dedekindZeta_residue K : ℂ)‖ + 1
  have he := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm.eventually
    (gt_mem_nhds (show ‖(dedekindZeta_residue K : ℂ)‖ < C by dsimp [C]; linarith))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  refine ⟨max 1 (max C (1 / (u - 1))), le_max_left _ _, fun B hB => ?_⟩
  have h1 : 1 ≤ B := (le_max_left _ _).trans hB
  have hb : 0 < B := zero_lt_one.trans_le h1
  have hle : 1 / B ≤ u - 1 := by
    rw [div_le_iff₀ hb, mul_comm]
    exact (div_le_iff₀ (sub_pos.mpr hu)).mp
      ((le_max_right _ _).trans ((le_max_right _ _).trans hB))
  have hw : 1 + 1 / B ∈ Set.Ioc 1 u :=
    ⟨lt_add_of_pos_right _ (by positivity), by linarith only [hle]⟩
  have h := hsub hw
  simp only [Set.mem_ofPred_eq] at h
  rw [norm_mul, ← ofReal_one, ← ofReal_sub, add_sub_cancel_left, norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div, one_mul, div_lt_iff₀ hb] at h
  exact h.le.trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) hb.le)

private lemma rep_nonneg {s : ℝ} (n : ℕ) :
    0 ≤ (LSeries.term (fun k => (qRepCount K k : ℂ)) (s : ℂ) n).re := by
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  rw [LSeries.term_of_ne_zero hn, ← ofReal_natCast, ← ofReal_natCast,
    ← ofReal_cpow (Nat.cast_nonneg n), ← ofReal_div, ofReal_re]
  positivity

lemma weak_finite_sum (hz : PoleControl K A) (hAB : A ≤ B) (hB : 0 < B)
    (hξ : ∀ I, ‖ξ I‖ ≤ 1) {s : ℂ} (hs : 1 - 1 / B ≤ s.re)
    (N : ℕ) (hN : (N : ℝ) ^ (2 / B) ≤ 9) :
    ‖∑ n ∈ Finset.Icc 1 N, qDirCoeff ξ n * (n : ℂ) ^ (-s)‖ ≤ A * B * 9 := by
  let w := 1 + 1 / B
  let f := LSeries.term (fun n => (qRepCount K n : ℂ)) (w : ℂ)
  have hsum : Summable f :=
    LSeriesSummable_qRepCount K (s := (w : ℂ)) (by simp [w]; positivity)
  have ht : ∑ n ∈ Finset.Icc 1 N, (f n).re ≤ A * B := by
    have hsum' : Summable (fun n => (f n).re) := Complex.reCLM.summable hsum
    refine (hsum'.sum_le_tsum _ (fun n _ => rep_nonneg n)).trans ?_
    rw [← Complex.re_tsum hsum]
    change (LSeries (fun n => (qRepCount K n : ℂ)) (w : ℂ)).re ≤ A * B
    rw [LSeries_qRepCount_eq_dedekindZeta]
    exact (re_le_norm _).trans (hz B hAB)
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right ht
    (by norm_num : (0 : ℝ) ≤ 9)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hn9 := (Real.rpow_le_rpow hn0.le hnN (by positivity : 0 ≤ 2 / B)).trans hN
  have he : (f n).re = (qRepCount K n : ℝ) * (n : ℝ) ^ (-w) := by
    have hn' : n ≠ 0 := by exact_mod_cast hn0.ne'
    dsimp [f]
    rw [LSeries.term_of_ne_zero hn', ← ofReal_natCast, ← ofReal_natCast,
      ← ofReal_cpow hn0.le, ← ofReal_div, ofReal_re, Real.rpow_neg hn0.le, div_eq_mul_inv]
  rw [he, norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn0, neg_re]
  calc
    _ ≤ (qRepCount K n : ℝ) * (n : ℝ) ^ (-w + 2 / B) := by
      exact mul_le_mul (norm_qDirCoeff_le hξ n)
        (Real.rpow_le_rpow_of_exponent_le hn1 (by
          dsimp [w]; rw [show (2 : ℝ) / B = 1 / B + 1 / B by ring]; linarith only [hs]))
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [Real.rpow_add hn0, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hn9 (by positivity)

structure WeakScale (K : Type) [Field K] [NumberField K] (δ B : ℝ) : Prop where
  pos : 0 < δ
  half : δ ≤ 1 / 2
  large : 5 ≤ B
  gap : 1 / B ≤ δ / 2
  pole : ∃ A : ℝ, 1 ≤ A ∧ PoleControl K A ∧ 9 * (A + 1 + 2 / δ) ≤ B

lemma weakScale_eventually (K : Type) [Field K] [NumberField K]
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∀ᶠ B : ℝ in atTop, WeakScale K δ B := by
  obtain ⟨A,hA,hz⟩ := exists_poleControl K
  filter_upwards [eventually_ge_atTop 5, eventually_ge_atTop (2 / δ),
    eventually_ge_atTop (9 * (A + 1 + 2 / δ))] with B hB h1 h2
  refine ⟨hδ, hδ', hB, ?_, A, hA, hz, h2⟩
  rw [div_le_div_iff₀ (by linarith only [hB] : 0 < B) (by norm_num : (0 : ℝ) < 2)]
  rw [div_le_iff₀ hδ] at h1
  linarith only [h1]

lemma WeakScale.zeta (h : WeakScale K δ B) {V : ℝ} (hv : B ≤ V) :
    ‖dedekindZeta K ((1 + 1 / V : ℝ) : ℂ)‖ ≤ B * V := by
  obtain ⟨A,hA,hz,hba⟩ := h.pole
  have hAB : A ≤ B := by linarith only [hA, hba, div_pos (by norm_num : (0 : ℝ) < 2) h.pos]
  exact (hz V (hAB.trans hv)).trans (mul_le_mul_of_nonneg_right hAB
    (by linarith only [h.large, hv]))

lemma weak_cutoff (hB : 5 ≤ B) :
    ∃ N : ℕ, Real.exp (B/2) ≤ N ∧ (N : ℝ) ^ (2 / B) ≤ 9 := by
  have hb : 0 < B := by linarith only [hB]
  let N : ℕ := ⌈Real.exp (B/2)⌉₊
  have he : 2 ≤ Real.exp (B/2) := by linarith only [hB, Real.add_one_le_exp (B/2)]
  have hN : (N : ℝ) ≤ Real.exp B := by
    have hceil : (N : ℝ) < Real.exp (B/2) + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [show Real.exp B = Real.exp (B/2) * Real.exp (B/2) by
      rw [← Real.exp_add, add_halves]]
    nlinarith only [he,hceil]
  refine ⟨N, Nat.le_ceil _, (Real.rpow_le_rpow (Nat.cast_nonneg N) hN
    (by positivity : 0 ≤ 2 / B)).trans ?_⟩
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    show B * (2/B) = 1 + 1 by field_simp; ring, Real.exp_add]
  nlinarith only [Real.exp_one_lt_three, Real.exp_pos 1]

theorem WeakScale.value (h : WeakScale K δ B) (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    (hD : 1 ≤ D) (hb : DirBound ξ δ D) {s : ℂ} (hs : 1 - 1 / B ≤ s.re)
    (hn : D * (‖s‖ + 2) ≤ Real.exp (B/2 * δ)) :
    ‖qLFunction ξ s‖ ≤ B ^ 2 := by
  obtain ⟨A,hA,hz,hba⟩ := h.pole
  have hB : 0 < B := by linarith only [h.large]
  have hAB : A ≤ B := by linarith only [hA, hba, div_pos (by norm_num : (0 : ℝ) < 2) h.pos]
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hsδ : 1 - δ < s.re := by linarith only [h.pos,h.gap,hs]
  obtain ⟨N, hN, hN9⟩ := weak_cutoff h.large
  have hNR : (1 : ℝ) ≤ N := (Real.one_le_exp (by positivity)).trans hN
  have hN1 : 1 ≤ N := by exact_mod_cast hNR
  have hNP : (0 : ℝ) < N := zero_lt_one.trans_le hNR
  have hAN : D * (‖s‖ + 2) ≤ (N : ℝ) ^ δ := by
    refine hn.trans (le_trans ?_ (Real.rpow_le_rpow (Real.exp_pos _).le hN h.pos.le))
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have hgap : 1 / (s.re - (1 - δ)) ≤ 2 / δ := by
    rw [div_le_div_iff₀ (sub_pos.mpr hsδ) h.pos]
    linarith only [hs, h.gap]
  have hbase : D * (‖s‖ + 2) * (N : ℝ) ^ ((1 - δ) - s.re) ≤ 9 := by
    refine (mul_le_mul_of_nonneg_right hAN (by positivity :
      0 ≤ (N : ℝ) ^ ((1 - δ) - s.re))).trans (le_trans ?_ hN9)
    rw [← Real.rpow_add hNP]
    exact Real.rpow_le_rpow_of_exponent_le hNR (by
      rw [show (2 : ℝ) / B = 1 / B + 1 / B by ring]
      linarith only [hs, one_div_pos.mpr hB])
  have ht₁ := weak_finite_sum hz hAB hB hξ hs N hN9
  have ht₂ : ‖qDirSum ξ N * (N : ℂ) ^ (-s)‖ ≤ 9 := by
    rw [norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hNP, neg_re]
    have hDA : D ≤ D * (‖s‖ + 2) :=
      le_mul_of_one_le_right hD0.le (by linarith only [norm_nonneg s])
    refine (mul_le_mul_of_nonneg_right (hb N hN1) (by positivity :
      0 ≤ (N : ℝ) ^ (-s.re))).trans ?_
    rw [mul_assoc, ← Real.rpow_add hNP, ← sub_eq_add_neg]
    exact (mul_le_mul_of_nonneg_right hDA (by positivity)).trans hbase
  have ht₃ : ‖s * qTail ξ N s‖ ≤ 2 / δ * 9 := by
    rw [norm_mul]
    have hDA : ‖s‖ * D ≤ D * (‖s‖ + 2) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith only) hD0.le
    refine (mul_le_mul_of_nonneg_left
      (qTail_norm_le h.pos h.half hD hb hNP hsδ) (norm_nonneg s)).trans ?_
    rw [show ‖s‖ * (D * (N : ℝ) ^ ((1 - δ) - s.re) / (s.re - (1 - δ))) =
      1 / (s.re - (1 - δ)) * (‖s‖ * D * (N : ℝ) ^ ((1 - δ) - s.re)) by ring]
    exact mul_le_mul hgap ((mul_le_mul_of_nonneg_right hDA (by positivity)).trans hbase)
      (by positivity) (div_nonneg (by norm_num) h.pos.le)
  rw [qLFunction_cutoff h.pos h.half hD hb hN1 hsδ]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans
    ((add_le_add (add_le_add ht₁ ht₂) ht₃).trans ?_))
  have ht : 0 ≤ 2 / δ := div_nonneg (by norm_num) h.pos.le
  have hle : 9 * (A + 1 + 2 / δ) * B ≤ B ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hba hB.le
  nlinarith only [hle, mul_nonneg ht (show 0 ≤ B - 1 by linarith only [h.large]), h.large]

theorem WeakScale.derivative (h : WeakScale K δ B) (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    (hD : 1 ≤ D) (hb : DirBound ξ δ D) {s : ℂ} (hs : 1 - 1 / B / 2 ≤ s.re)
    (hn : D * (‖s‖ + 3) ≤ Real.exp (B/2 * δ)) :
    ‖deriv (qLFunction ξ) s‖ ≤ B ^ 4 := by
  have hB : 0 < B := by linarith only [h.large]
  let r := 1 / B / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : ∀ z : ℂ, dist z s ≤ r → 1 - 1 / B ≤ z.re ∧ 1 - δ < z.re := by
    intro z hz
    have hd := Complex.re_le_norm (s - z)
    rw [Complex.sub_re, ← dist_eq_norm, dist_comm] at hd
    dsimp [r] at hz
    constructor <;> linarith only [hd, hz, hs, h.gap, h.pos]
  have hdiff : DiffContOnCl ℂ (qLFunction ξ) (Metric.ball s r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro z hz
    exact (qLFunction_differentiableAt h.pos h.half hD hb
      (hre z (Metric.mem_closedBall.mp hz)).2).differentiableWithinAt
  have hcircle : ∀ z ∈ Metric.sphere s r, ‖qLFunction ξ z‖ ≤ B ^ 2 := by
    intro z hz
    have hd := Metric.mem_sphere.mp hz
    refine h.value hξ hD hb (hre z hd.le).1
      ((mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hD)).trans hn)
    have ht : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z - s) s
    dsimp [r] at hd
    linarith only [ht, hd, h.gap, h.half]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff hcircle).trans ?_
  calc
    _ = B ^ 3 * 2 := by dsimp [r]; field_simp
    _ ≤ B ^ 3 * B := mul_le_mul_of_nonneg_left (by linarith only [h.large]) (by positivity)
    _ = _ := by ring

theorem WeakScale.lipschitz (h : WeakScale K δ B) (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    (hD : 1 ≤ D) (hb : DirBound ξ δ D) {R : ℝ}
    (hn : D * (R + 3) ≤ Real.exp (B/2 * δ)) {z w : ℂ}
    (hz : 1 - 1 / B / 2 ≤ z.re) (hw : 1 - 1 / B / 2 ≤ w.re)
    (hnz : ‖z‖ ≤ R) (hnw : ‖w‖ ≤ R) :
    ‖qLFunction ξ z - qLFunction ξ w‖ ≤ B ^ 4 * ‖z - w‖ := by
  let S : Set ℂ := {s : ℂ | 1 - 1 / B / 2 ≤ s.re} ∩ Metric.closedBall 0 R
  have hS : Convex ℝ S := (convex_halfSpace_re_ge _).inter (convex_closedBall 0 _)
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := S) ?_ ?_ hS
    ⟨hw, by simpa [Metric.mem_closedBall] using hnw⟩
    ⟨hz, by simpa [Metric.mem_closedBall] using hnz⟩
  · intro s hs
    apply qLFunction_differentiableAt h.pos h.half hD hb
    have hsr : 1 - 1 / B / 2 ≤ s.re := hs.1
    linarith only [hsr,h.pos,h.gap]
  · intro s hs
    have hsn : ‖s‖ ≤ R := by simpa [Metric.mem_closedBall] using hs.2
    exact h.derivative hξ hD hb hs.1
      ((mul_le_mul_of_nonneg_left (add_le_add_left hsn _) (zero_le_one.trans hD)).trans hn)

end Seven
end
end

section
/- Common modulus exceptional character. No preliminary reduction to a
   primitive character or lower bound on an individual L(1) is used. -/

open NumberField CMGold Complex
open scoped Classical
noncomputable section
namespace Seven

variable {K : Type} [Field K] [NumberField K]
variable {B D δ : ℝ}

private lemma WeakScale.short_shift (h : WeakScale K δ B) {ξ : IdealChar K}
    (hξ : ∀ I, ‖ξ I‖ ≤ 1) (hD : 1 ≤ D) (hb : DirBound ξ δ D)
    (hn : D * 5 ≤ Real.exp (B/2 * δ)) (hs : ‖qLFunction ξ 1‖ ≤ 1 / B ^ 8) :
    ‖qLFunction ξ ((1 + 1 / B ^ 12 : ℝ) : ℂ)‖ ≤ 2 / B ^ 8 := by
  have hB : 0 < B := by linarith only [h.large]
  have h1 : 1 ≤ B := by linarith only [h.large]
  have ht : 1 / B ^ 12 ≤ 1 := one_div_le_one_div_of_le one_pos
    (one_le_pow₀ h1) |>.trans_eq one_div_one
  let z := ((1 + 1 / B ^ 12 : ℝ) : ℂ)
  have hz : 1 ≤ z.re := le_add_of_nonneg_right (by positivity : 0 ≤ (1 : ℝ) / B ^ 12)
  have hnz : ‖z‖ ≤ 2 := by
    rw [show z = ((1 + 1 / B ^ 12 : ℝ) : ℂ) by rfl, norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith only [ht]
  have hle := h.lipschitz hξ hD hb (R := 2) (by norm_num; exact hn)
    (z := z) (w := 1) (by linarith only [hz,one_div_pos.mpr hB])
    (by rw [one_re]; linarith only [one_div_pos.mpr hB]) hnz (by norm_num)
  have he : ‖z - 1‖ = 1 / B ^ 12 := by
    dsimp [z]
    rw [← ofReal_one, ← ofReal_sub, add_sub_cancel_left, norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  rw [he] at hle
  refine (norm_le_norm_sub_add (qLFunction ξ z) (qLFunction ξ 1)).trans
    ((add_le_add hle hs).trans ?_)
  exact le_of_eq (by field_simp; ring)

/-- If both real characters have a small value at 1, the product does
    not satisfy the same power saving as the two individual characters. -/
theorem WeakScale.no_pair (h : WeakScale K δ B) {ξ ψ : IdealChar K}
    (hx : realIdeal ξ) (hy : realIdeal ψ)
    (hD : 1 ≤ D) (hn : D * 5 ≤ Real.exp (B/2 * δ))
    (hb : DirBound ξ δ D) (hb' : DirBound ψ δ D)
    (hs : ‖qLFunction ξ 1‖ ≤ 1 / B ^ 8) (hs' : ‖qLFunction ψ 1‖ ≤ 1 / B ^ 8) :
    ¬DirBound (ξ * ψ) δ D := by
  intro hp
  have hB : 0 < B := by linarith only [h.large]
  have h1 : 1 ≤ B := by linarith only [h.large]
  have hv : B ≤ B ^ 12 := le_self_pow₀ h1 (by decide)
  let σ := 1 + 1 / B ^ 12
  have hσ : 1 < σ := lt_add_of_pos_right _ (by positivity)
  have hr : 1 < (σ : ℂ).re := hσ
  have hσ2 : ‖(σ : ℂ)‖ ≤ 2 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hσ)]
    have ht : 1 / B ^ 12 ≤ 1 := (one_div_le_one_div_of_le one_pos
      (h1.trans hv)).trans_eq one_div_one
    dsimp [σ]
    linarith only [ht]
  have hxy := h.value (hx.mul hy).norm_le hD hp (s := (σ : ℂ))
    (by linarith only [hr,one_div_pos.mpr hB])
    ((mul_le_mul_of_nonneg_left (by linarith only [hσ2]) (zero_le_one.trans hD)).trans hn)
  have hpair := pair_euler_lower hx hy hσ
  rw [qDirCoeff_idealOne, LSeries_qRepCount_eq_dedekindZeta,
    ← qLFunction_eq_LSeries hx.norm_le hr, ← qLFunction_eq_LSeries hy.norm_le hr,
    ← qLFunction_eq_LSeries (hx.mul hy).norm_le hr] at hpair
  have hu : 1 ≤ B * B ^ 12 * (2 / B ^ 8) * (2 / B ^ 8) * B ^ 2 := by
    refine hpair.trans ?_
    gcongr
    · exact h.zeta hv
    · exact h.short_shift hx.norm_le hD hb hn hs
    · exact h.short_shift hy.norm_le hD hb' hn hs'
  have ht : 1 ≤ 4 / B := hu.trans_eq (by field_simp; norm_num)
  rw [le_div_iff₀ hB] at ht
  linarith only [ht,h.large]

def Exceptional {d : 𝓞 K} (B : ℝ) (χ : QChar d) : Prop :=
  χ ≠ 1 ∧ χ ^ 2 = 1 ∧ ∃ ξ : IdealChar K,
    (∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z) ∧
    ‖qLFunction ξ 1‖ ≤ 1 / B ^ 8

/-- At most one exceptional finite character at the full common modulus. -/
theorem WeakScale.exceptional_subsingleton [IsPrincipalIdealRing (𝓞 K)]
    (h : WeakScale K δ B) {C : ℝ} {M : ℕ} (hr : RayBound K δ C M)
    {d : 𝓞 K} (hd : d ≠ 0) (hD : 1 ≤ C * (nrm d : ℝ) ^ M)
    (hn : C * (nrm d : ℝ) ^ M * 5 ≤ Real.exp (B/2 * δ)) :
    Set.Subsingleton {χ : QChar d | Exceptional B χ} := by
  rintro χ ⟨hχ,hχ₂,ξ,hx,hs⟩ χ' ⟨hχ',hχ'₂,ψ,hy,hs'⟩
  by_contra hne
  exact h.no_pair (realIdeal_of_quadratic hχ₂ hx) (realIdeal_of_quadratic hχ'₂ hy)
    hD hn (hr hd χ hχ hχ₂ ξ hx) (hr hd χ' hχ' hχ'₂ ψ hy) hs hs'
    (rayBound_product hr hd hχ₂ hχ'₂ hne hx hy)

end Seven
end
end

section
/- Principal series on the right of one. The power saving for counting
   ideals removes the pole from the long integral. The cut-off identity
   is adapted from CMGold.HeckeAbel and zc635, QGold5HeckeL2 (Apache-2.0). -/

open NumberField CMGold Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace Seven

variable {K : Type} [Field K] [NumberField K]
variable {B D δ : ℝ}

structure CountPower (K : Type) [Field K] [NumberField K] (δ D : ℝ) : Prop where
  one : 1 ≤ D
  residue : dedekindZeta_residue K ≤ D
  pos : 0 < δ
  half : δ ≤ 1 / 2
  card : ∀ t : ℝ, 1 ≤ t →
    ‖qDirSum (idealOne K) ⌊t⌋₊ - (dedekindZeta_residue K : ℂ) * t‖ ≤ D * t ^ (1 - δ)

lemma countPower_of_card (hδ : 0 < δ) (hδ' : δ ≤ 1/2) {C : ℝ} (hC : 1 ≤ C)
    (hc : ∀ N : ℕ, 1 ≤ N → |((idealBall K N).card:ℝ) - (N:ℝ) * dedekindZeta_residue K| ≤
      C * (N:ℝ)^(1-δ)) : CountPower K δ (C + dedekindZeta_residue K) := by
  have hr := dedekindZeta_residue_pos K
  refine ⟨by linarith only [hC, hr], by linarith only [hC], hδ, hδ', fun t ht => ?_⟩
  have ht0 := zero_lt_one.trans_le ht
  have hn : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have he : qDirSum (idealOne K) ⌊t⌋₊ = (((idealBall K ⌊t⌋₊).card : ℝ) : ℂ) := by
    rw [qDirSum, Finset.sum_congr rfl (fun I hI => idealOne_apply (mem_idealBall.mp hI).1)]
    simp
  rw [he, ← ofReal_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs, add_mul]
  have hd : |t - (⌊t⌋₊ : ℝ)| ≤ t ^ (1 - δ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht0.le))]
    exact (by linarith only [Nat.lt_floor_add_one t] : t - (⌊t⌋₊ : ℝ) ≤ 1).trans
      (Real.one_le_rpow ht (by linarith only [hδ']))
  have h1 := (hc _ hn).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le ht0.le) (by linarith only [hδ']))
    (zero_le_one.trans hC))
  have h2 := mul_le_mul_of_nonneg_left hd hr.le
  rw [← abs_of_pos hr, ← abs_mul] at h2
  rw [abs_of_pos hr] at h2
  exact (abs_sub_le _ ((⌊t⌋₊ : ℝ) * dedekindZeta_residue K) _).trans
    (add_le_add h1 (by rw [abs_sub_comm, mul_comm (⌊t⌋₊ : ℝ), ← mul_sub]; exact h2))

lemma CountPower.linear (c : CountPower K δ D) {t : ℝ} (ht : 1 ≤ t) :
    ‖qDirSum (idealOne K) ⌊t⌋₊‖ ≤ 2 * D * t := by
  have hd := zero_le_one.trans c.one
  have ht0 := zero_le_one.trans ht
  have hs : t ^ (1 - δ) ≤ t := by
    simpa using Real.rpow_le_rpow_of_exponent_le ht (sub_le_self (1 : ℝ) c.pos.le)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add (c.card t ht) le_rfl).trans ?_)
  rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0,
    abs_of_pos (dedekindZeta_residue_pos K)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hs hd)
    (mul_le_mul_of_nonneg_right c.residue ht0)).trans_eq (by ring)

private lemma CountPower.integrable (c : CountPower K δ D) {s : ℂ} (hs : 1 < s.re)
    {u : ℝ} (hu : 1 ≤ u) :
    IntegrableOn (fun t : ℝ => qDirSum (idealOne K) ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi u) := by
  have hu0 := zero_lt_one.trans_le hu
  have hi := (integrableOn_Ioi_rpow_of_lt (neg_lt_neg hs) hu0).const_mul (2 * D)
  have hm : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi u)) :=
    (integrableOn_Ioi_cpow_of_lt (by simp; linarith only [hs]) hu0).aestronglyMeasurable
  refine hi.mono' ((measurable_qDirSum_floor _).aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := hu0.trans ht
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, neg_re, add_re, one_re]
  refine (mul_le_mul_of_nonneg_right (c.linear (hu.trans (le_of_lt ht)))
    (by positivity : 0 ≤ t ^ (-(s.re + 1)))).trans_eq ?_
  rw [mul_assoc, show t * t ^ (-(s.re + 1)) = t ^ (1:ℝ) * t ^ (-(s.re + 1)) by
    rw [Real.rpow_one], ← Real.rpow_add ht0,
    show 1 + -(s.re + 1) = -s.re by ring]

private lemma CountPower.cutoff (c : CountPower K δ D) {s : ℂ} (hs : 1 < s.re)
    {N : ℕ} (hN : 1 ≤ N) :
    dedekindZeta K s =
      (∑ n ∈ Finset.Icc 1 N, qDirCoeff (idealOne K) n * (n : ℂ) ^ (-s)) -
      qDirSum (idealOne K) N * (N : ℂ) ^ (-s) + s * qTail (idealOne K) N s := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have htail := intervalIntegral.integral_Ioi_sub_Ioi (c.integrable hs le_rfl) hNR
  have h0 : qDirCoeff (idealOne K) 0 = 0 := by simp [qDirCoeff, idealLayer_zero]
  have hab := OAI.LargePrimeGaps.weighted_sum_abel h0 hN (zero_lt_one.trans hs)
  have hint : (∫ t in (1 : ℝ)..(N : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, qDirCoeff (idealOne K) n) * (t : ℂ) ^ (-(s + 1))) =
      qTail (idealOne K) 1 s - qTail (idealOne K) N s := by
    rw [← qTail, ← qTail] at htail
    exact (intervalIntegral.integral_congr (fun t _ => by
      rw [qDirSum_eq_sum_qDirCoeff])).trans htail.symm
  rw [hint, ← qDirSum_eq_sum_qDirCoeff] at hab
  rw [← LSeries_qRepCount_eq_dedekindZeta, ← qDirCoeff_idealOne,
    ← qLFunction_eq_LSeries norm_idealOne_le_one hs, qLFunction]
  linear_combination -hab

private lemma CountPower.tail (c : CountPower K δ D) {s : ℂ} (hs : 1 < s.re)
    {u : ℝ} (hu : 1 ≤ u) :
    ‖qTail (idealOne K) u s - (dedekindZeta_residue K : ℂ) *
      (-(u : ℂ) ^ (-s + 1) / (-s + 1))‖ ≤ D * u ^ (-δ) / δ := by
  have hu0 := zero_lt_one.trans_le hu
  have hi := (integrableOn_Ioi_cpow_of_lt (show (-s).re < -1 by
    rw [neg_re]; exact neg_lt_neg hs) hu0)
  have hr : -δ - 1 < -1 := by linarith only [c.pos]
  have hj := (integrableOn_Ioi_rpow_of_lt hr hu0).const_mul D
  rw [qTail, ← integral_Ioi_cpow_of_lt (show (-s).re < -1 by rw [neg_re]; exact neg_lt_neg hs) hu0,
    ← integral_const_mul, ← integral_sub (c.integrable hs hu) (hi.const_mul _)]
  refine (norm_integral_le_of_norm_le hj ?_).trans_eq ?_
  swap
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt hr hu0, sub_add_cancel,
      neg_div_neg_eq, mul_div_assoc]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 := hu.trans (le_of_lt ht)
  have ht0 : 0 < t := hu0.trans ht
  have he : (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    have hn : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
    rw [show -s = 1 + -(s+1) by ring, cpow_add _ _ hn, cpow_one]
  rw [he, ← mul_assoc, ← sub_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht0,
    neg_re, add_re, one_re]
  refine (mul_le_mul_of_nonneg_right (c.card _ ht1) (by positivity :
    0 ≤ t ^ (-(s.re + 1)))).trans ?_
  rw [mul_assoc, ← Real.rpow_add ht0]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith only [hs])) (zero_le_one.trans c.one)

private lemma CountPower.tail_mul (c : CountPower K δ D) {s : ℂ} (hs : 1 < s.re)
    {u : ℝ} (hu : 1 ≤ u) (hn : ‖s‖ * D ≤ u ^ δ) :
    ‖s * qTail (idealOne K) u s‖ ≤ 1 / δ + D * (1 + 1 / ‖s - 1‖) := by
  have hu0 := zero_lt_one.trans_le hu
  have hd := zero_le_one.trans c.one
  have hn0 : 0 < ‖s - 1‖ := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
    intro he; rw [he,one_re] at hs; exact lt_irrefl _ hs
  have hpn : u ^ (-s.re + 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hu (by linarith only [hs])
  have hsn : ‖s‖ / ‖s - 1‖ ≤ 1 + 1 / ‖s - 1‖ := by
    rw [div_le_iff₀ hn0, add_mul, one_mul, div_mul_cancel₀ _ hn0.ne']
    simpa using norm_le_norm_sub_add s 1
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ _).trans
    (add_le_add (c.tail hs hu) le_rfl)) (norm_nonneg s)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [← mul_div_assoc, ← mul_assoc]
    apply div_le_div_of_nonneg_right _ c.pos.le
    exact (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hu0.le _)).trans_eq
      (by rw [← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero])
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (dedekindZeta_residue_pos K),
    norm_div, norm_neg, norm_cpow_eq_rpow_re_of_pos hu0, add_re, neg_re, one_re,
    show -s + 1 = -(s - 1) by ring, norm_neg]
  calc
    _ = (dedekindZeta_residue K * u ^ (-s.re + 1)) * (‖s‖ / ‖s - 1‖) := by ring
    _ ≤ _ := mul_le_mul
      ((mul_le_of_le_one_right (dedekindZeta_residue_pos K).le hpn).trans c.residue)
      hsn (by positivity) hd

theorem WeakScale.principal (h : WeakScale K δ B) (c : CountPower K δ D)
    (hd : D ≤ B) {s : ℂ} (hs : 1 < s.re) (hn : ‖s‖ * D ≤ Real.exp (B/2 * δ)) :
    ‖dedekindZeta K s‖ ≤ B ^ 3 * (1 + 1 / ‖s - 1‖) := by
  obtain ⟨A,hA,hz,hba⟩ := h.pole
  have hB : 0 < B := by linarith only [h.large]
  have hAB : A ≤ B := by linarith only [hA, hba, div_pos (by norm_num : (0 : ℝ) < 2) h.pos]
  obtain ⟨N, hN, hN9⟩ := weak_cutoff h.large
  have hNR : (1 : ℝ) ≤ N := (Real.one_le_exp (by positivity)).trans hN
  have hN1 : 1 ≤ N := by exact_mod_cast hNR
  have hNP : (0 : ℝ) < N := zero_lt_one.trans_le hNR
  have hAN : ‖s‖ * D ≤ (N : ℝ) ^ δ := by
    refine hn.trans (le_trans ?_ (Real.rpow_le_rpow (Real.exp_pos _).le hN h.pos.le))
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have ht₁ := weak_finite_sum hz hAB hB norm_idealOne_le_one (s := s)
    (by linarith only [hs,one_div_pos.mpr hB]) N hN9
  have ht₂ : ‖qDirSum (idealOne K) N * (N : ℂ) ^ (-s)‖ ≤ 2 * D := by
    have hl := c.linear hNR
    rw [Nat.floor_natCast] at hl
    rw [norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hNP, neg_re]
    refine (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (N : ℝ) ^ (-s.re))).trans ?_
    rw [mul_assoc, mul_comm (N : ℝ), ← Real.rpow_add_one hNP.ne']
    exact mul_le_of_le_one_right (by linarith only [c.one])
      (Real.rpow_le_one_of_one_le_of_nonpos hNR (by linarith only [hs]))
  have ht₃ := c.tail_mul hs hNR hAN
  rw [c.cutoff hs hN1]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans
    ((add_le_add (add_le_add ht₁ ht₂) ht₃).trans ?_))
  have hg : 1 / δ ≤ B := by
    rw [show (2 : ℝ) / δ = 1 / δ + 1 / δ by ring] at hba
    linarith only [hA,hba,h.large]
  have hu : 9 * A ≤ B := by linarith only [hba, div_pos (by norm_num : (0 : ℝ) < 2) h.pos]
  have ht : 1 ≤ 1 + 1 / ‖s - 1‖ := le_add_of_nonneg_right (by positivity)
  have hl : A * B * 9 + 2 * D + 1 / δ ≤ B ^ 2 + 3 * B := by
    nlinarith only [hd,hg,mul_le_mul_of_nonneg_right hu hB.le]
  have hl' : B ^ 2 + 3 * B + D ≤ B ^ 3 := by
    nlinarith only [hd,h.large,mul_le_mul_of_nonneg_right h.large (sq_nonneg B)]
  rw [← add_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl' (zero_le_one.trans ht))
  rw [add_mul (B^2 + _)]
  exact add_le_add (hl.trans (le_mul_of_one_le_right (by positivity) ht)) le_rfl

end Seven
end
end

section
/- Quantitative 3-4-1 estimate for a nonexceptional ray. The square may
   be principal. We use the positivity theorem of CMGold.Hecke, including
   the freedom to restore the missing Euler factors for that square. -/

open NumberField CMGold Complex
open scoped Classical
noncomputable section
namespace Seven

variable {K : Type} [Field K] [NumberField K]
variable {B D E δ σ t : ℝ} {ξ : IdealChar K}

structure RayInput (ξ : IdealChar K) (δ D B : ℝ) : Prop where
  norm : ∀ J, ‖ξ J‖ ≤ 1
  one : 1 ≤ D
  bound : DirBound ξ δ D
  square : DirBound (ξ * ξ) δ D ∨
    realIdeal ξ ∧ 1 / B^8 ≤ ‖qLFunction ξ 1‖

lemma RayInput.enlarge (h : RayInput ξ δ D B) (hb : 0 < B) {C : ℝ} (hc : B ≤ C) :
    RayInput ξ δ D C := by
  refine ⟨h.norm,h.one,h.bound,h.square.imp_right (fun ⟨hx,hs⟩ => ⟨hx,le_trans ?_ hs⟩)⟩
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hb.le hc 8)

private lemma line_norm (hσ : 1 ≤ σ) (hσ' : σ ≤ 2) (t : ℝ) :
    ‖(σ : ℂ) + I * t‖ ≤ 2 + |t| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_I,one_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans hσ)]
  exact add_le_add hσ' le_rfl

private lemma power_gap {B : ℝ} (hb : 5 ≤ B) {m n : ℕ} (h : m < n) :
    5 * B ^ m ≤ B ^ n := by
  have hb0 : 0 < B := by linarith only [hb]
  calc
    _ ≤ B * B ^ m := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = B ^ (m+1) := by rw [pow_succ']
    _ ≤ _ := pow_le_pow_right₀ (by linarith only [hb]) h

private lemma frac_gap {B : ℝ} (hb : 5 ≤ B) {m n : ℕ} (h : m < n) :
    5 / B ^ n ≤ 1 / B ^ m := by
  have hb0 : 0 < B := by linarith only [hb]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact power_gap hb h

private lemma WeakScale.triple (h : WeakScale K δ B) (r : RayInput ξ δ D B)
    (c : CountPower K δ E) (he : E ≤ B)
    (hd : E ≤ D) (hn : D * (2 * |t| + 6) ≤ Real.exp (B/2 * δ))
    (hσ : 1 < σ) (hσ' : σ ≤ 2) :
    (1 ≤ ‖dedekindZeta K (σ : ℂ)‖ ^ 3 *
      ‖qLFunction ξ ((σ : ℂ) + I * t)‖ ^ 4 *
        (B ^ 3 * (1 + 1 / ‖(σ : ℂ) + 2 * I * t - 1‖)) ∧
        1 / B ^ 8 ≤ ‖qLFunction ξ 1‖) ∨
    (1 ≤ ‖dedekindZeta K (σ : ℂ)‖ ^ 3 *
      ‖qLFunction ξ ((σ : ℂ) + I * t)‖ ^ 4 * B ^ 2) := by
  have hB : 0 < B := by linarith only [h.large]
  have hD := zero_le_one.trans r.one
  have hr : 1 < ((σ : ℂ) + I * t).re := by simpa
  have hr' : 1 < ((σ : ℂ) + 2 * I * t).re := by simp; exact hσ
  have hnorm : ‖(σ : ℂ) + 2 * I * t‖ ≤ 2 + 2 * |t| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_I,mul_one,norm_real,norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (zero_lt_one.trans hσ).le]
    norm_num
    exact hσ'
  rcases r.square with hb | ⟨hx,hl⟩
  · right
    have hx : ∀ J, ‖(ξ * ξ) J‖ ≤ 1 := by
      intro J
      change ‖ξ J * ξ J‖ ≤ 1
      rw [norm_mul]; exact (mul_le_mul (r.norm _) (r.norm _) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    have ht := qLSeries_three_four_one r.norm hx
      (fun J _ => (sq (ξ J)).symm) hσ t
    rw [LSeries_qRepCount_eq_dedekindZeta, ← qLFunction_eq_LSeries r.norm hr,
      ← qLFunction_eq_LSeries hx hr'] at ht
    refine ht.trans (mul_le_mul_of_nonneg_left (h.value hx r.one hb ?_ ?_) (by positivity))
    · linarith only [hr',one_div_pos.mpr hB]
    · exact (mul_le_mul_of_nonneg_left (by linarith only [hnorm]) hD).trans hn
  · left
    refine ⟨?_,hl⟩
    have hsq : ∀ J, ξ J ≠ 0 → idealOne K J = ξ J ^ 2 := by
      intro J hJ
      have hJ' : J ≠ 0 := fun heq => hJ (heq ▸ map_zero _)
      rw [idealOne_apply hJ']
      rcases hx J with h | h | h
      · exact (hJ h).elim
      · rw [h, one_pow]
      · rw [h, neg_sq, one_pow]
    have ht := qLSeries_three_four_one r.norm norm_idealOne_le_one hsq hσ t
    rw [qDirCoeff_idealOne, LSeries_qRepCount_eq_dedekindZeta,
      LSeries_qRepCount_eq_dedekindZeta, ← qLFunction_eq_LSeries r.norm hr] at ht
    refine ht.trans (mul_le_mul_of_nonneg_left (h.principal c he hr' ?_) (by positivity))
    rw [mul_comm]
    exact (mul_le_mul hd (by linarith only [hnorm]) (norm_nonneg _) hD).trans hn

private lemma pole_slope {n : ℕ} {w : ℂ} (hB : 5 ≤ B) (hw : 1 / B ^ n ≤ ‖w‖) :
    B ^ 3 * (1 + 1 / ‖w‖) ≤ B ^ (n + 4) := by
  have hb : 0 < B := by linarith only [hB]
  have hi : 1 / ‖w‖ ≤ B ^ n := by
    simpa using one_div_le_one_div_of_le (by positivity) hw
  have h1 : 1 ≤ B ^ n := one_le_pow₀ (by linarith only [hB])
  calc
    _ ≤ B ^ 3 * (5 * B ^ n) := mul_le_mul_of_nonneg_left (by linarith only [hi,h1])
      (by positivity)
    _ = 5 * B ^ (n + 3) := by rw [pow_add]; ring
    _ ≤ _ := power_gap hB (by omega)

private lemma lower_four {a b y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y)
    (hprod : 1 ≤ a ^ 3 * y ^ 4 * b)
    {u v ℓ : ℕ} (hB : 5 ≤ B) (ha' : a ≤ B ^ u) (hb' : b ≤ B ^ v)
    (he : 3*u + v = 4*ℓ) : 1 / B ^ ℓ ≤ y := by
  have hb : 0 < B := by linarith only [hB]
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hy
  have ht : 1 ≤ (B ^ u) ^ 3 * y ^ 4 * B ^ v := by
    refine (hprod.trans (mul_le_mul_of_nonneg_left hb' (by positivity))).trans ?_
    gcongr
  rw [div_pow,one_pow,div_le_iff₀ (by positivity)]
  refine ht.trans_eq ?_
  rw [← pow_mul, ← pow_mul, mul_comm _ (y^4), mul_assoc, ← pow_add,
    show u*3 + v = ℓ*4 by omega]

private lemma WeakScale.lower_far (h : WeakScale K δ B) (r : RayInput ξ δ D B)
    (c : CountPower K δ E) (he : E ≤ B)
    (hd : E ≤ D) (hn : D * (2 * |t| + 6) ≤ Real.exp (B/2 * δ))
    (hσ : 1 + 1 / B ^ 40 ≤ σ) (hσ' : σ ≤ 2) :
    1 / B ^ 44 ≤ ‖qLFunction ξ ((σ : ℂ) + I * t)‖ := by
  have hB : 0 < B := by linarith only [h.large]
  have h1 : 1 < σ := (lt_add_of_pos_right _ (by positivity : 0 < 1 / B ^ 40)).trans_le hσ
  have hr : 1 < (σ : ℂ).re := h1
  have hz : ‖dedekindZeta K (σ : ℂ)‖ ≤ B ^ 44 := by
    refine (h.principal c he hr ?_).trans (pole_slope (n := 40) h.large ?_)
    · rw [mul_comm, norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans h1)]
      exact (mul_le_mul hd (by linarith only [hσ',abs_nonneg t]) (zero_lt_one.trans h1).le
        (zero_le_one.trans r.one)).trans hn
    · refine le_trans ?_ (re_le_norm _)
      rw [sub_re,ofReal_re,one_re]; linarith only [hσ]
  rcases h.triple r c he hd hn h1 hσ' with ⟨hp,_⟩ | hp
  · apply lower_four (norm_nonneg _) (norm_nonneg _) hp h.large hz
      (pole_slope (n := 40) h.large ?_) (by decide)
    refine le_trans ?_ (re_le_norm _)
    simp [-one_div]
    linarith only [hσ]
  · exact lower_four (norm_nonneg _) (norm_nonneg _) hp h.large hz
      (pow_le_pow_right₀ (by linarith only [h.large]) (by decide : 2 ≤ 44)) (by decide)

private lemma WeakScale.sample (h : WeakScale K δ B) (r : RayInput ξ δ D B)
    (c : CountPower K δ E) (he : E ≤ B)
    (hd : E ≤ D) (hn : D * (2 * |t| + 6) ≤ Real.exp (B/2 * δ)) :
    1 / B ^ 35 ≤ ‖qLFunction ξ (((1 + 1 / B ^ 40 : ℝ) : ℂ) + I * t)‖ := by
  have hB : 0 < B := by linarith only [h.large]
  have h1 : 1 ≤ B := by linarith only [h.large]
  have hv : B ≤ B ^ 40 := le_self_pow₀ h1 (by decide)
  let a := 1 + 1 / B ^ 40
  let z := (a : ℂ) + I * t
  have ha : 1 < a := lt_add_of_pos_right _ (by positivity)
  have ha' : a ≤ 2 := by
    have ht := (one_div_le_one_div_of_le one_pos (h1.trans hv)).trans_eq one_div_one
    dsimp [a]; linarith only [ht]
  have hz : ‖dedekindZeta K (a : ℂ)‖ ≤ B ^ 41 := (h.zeta hv).trans_eq
    (pow_succ' B 40).symm
  rcases h.triple r c he hd hn ha ha' with ⟨hp,hl⟩ | hp
  · by_cases ht : 1 / B ^ 13 ≤ |t|
    · apply lower_four (norm_nonneg _) (norm_nonneg _) hp h.large hz
        (pole_slope (n := 13) h.large ?_) (by decide)
      refine le_trans ?_ (abs_im_le_norm _)
      simp [-one_div,abs_mul]
      linarith only [ht,abs_nonneg t]
    have ht' := le_of_not_ge ht
    have hsn : ‖z - 1‖ ≤ 2 / B ^ 13 := by
      have hm := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ h1 (by decide : 13 ≤ 40))
      rw [show z - 1 = ((1 / B ^ 40 : ℝ) : ℂ) + I * t by dsimp [z,a]; push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_I,one_mul,norm_real,norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_pos (by positivity), show (2 : ℝ) / B ^ 13 =
        1 / B ^ 13 + 1 / B ^ 13 by ring]
      exact add_le_add hm ht'
    have hs : 1 ≤ z.re := by simpa [z] using ha.le
    have hdiff := h.lipschitz r.norm r.one r.bound (R := 2 + |t|)
      ((mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg t])
        (zero_le_one.trans r.one)).trans hn)
      (z := z) (w := 1) (by linarith only [hs,one_div_pos.mpr hB])
      (by rw [one_re]; linarith only [one_div_pos.mpr hB]) (line_norm ha.le ha' t)
      (by rw [norm_one]; linarith only [abs_nonneg t])
    have hdif : ‖qLFunction ξ z - qLFunction ξ 1‖ ≤ 2 / B ^ 9 :=
      hdiff.trans ((mul_le_mul_of_nonneg_left hsn (by positivity)).trans_eq (by field_simp))
    have htr := norm_le_norm_sub_add (qLFunction ξ 1) (qLFunction ξ z)
    rw [norm_sub_rev] at htr
    refine (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ h1 (by decide : 9 ≤ 35))).trans ?_
    have hg := frac_gap h.large (by decide : 8 < 9)
    rw [show (5 : ℝ) / B ^ 9 = 2 / B ^ 9 + 3 * (1 / B ^ 9) by ring] at hg
    linarith only [hl, hdif, htr, hg, show 0 < 1 / B ^ 9 by positivity]
  · exact lower_four (norm_nonneg _) (norm_nonneg _) hp h.large hz
      (pow_le_pow_right₀ h1 (by decide : 2 ≤ 17)) (by decide)

theorem WeakScale.ray_lower (h : WeakScale K δ B) (r : RayInput ξ δ D B)
    (c : CountPower K δ E) (he : E ≤ B)
    (hd : E ≤ D) (hn : D * (2 * |t| + 6) ≤ Real.exp (B/2 * δ))
    (hσ : 1 ≤ σ) (hσ' : σ ≤ 2) :
    1 / B ^ 44 ≤ ‖qLFunction ξ ((σ : ℂ) + I * t)‖ := by
  by_cases hfar : 1 + 1 / B ^ 40 ≤ σ
  · exact h.lower_far r c he hd hn hfar hσ'
  have hu := le_of_not_ge hfar
  have hB : 0 < B := by linarith only [h.large]
  have h1 : 1 ≤ B := by linarith only [h.large]
  let a := 1 + 1 / B ^ 40
  let z := (a : ℂ) + I * t
  let w := (σ : ℂ) + I * t
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have ha' : a ≤ 2 := by
    have ht := (one_div_le_one_div_of_le one_pos (one_le_pow₀ (n := 40) h1)).trans_eq one_div_one
    dsimp [a]; linarith only [ht]
  have hz : 1 ≤ z.re := by simpa [z] using ha
  have hw : 1 ≤ w.re := by simpa [w] using hσ
  have hl : 1 / B ^ 35 ≤ ‖qLFunction ξ z‖ := h.sample r c he hd hn
  have hm : ‖z - w‖ ≤ 1 / B ^ 40 := by
    dsimp [z,w]
    rw [add_sub_add_right_eq_sub, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith only [hσ]
  have hdiff := h.lipschitz r.norm r.one r.bound (R := 2 + |t|)
    ((mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg t])
      (zero_le_one.trans r.one)).trans hn)
    (z := z) (w := w) (by linarith only [hz,one_div_pos.mpr hB])
    (by linarith only [hw,one_div_pos.mpr hB]) (line_norm ha ha' t) (line_norm hσ hσ' t)
  have hdif : ‖qLFunction ξ z - qLFunction ξ w‖ ≤ 1 / B ^ 36 :=
    hdiff.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by field_simp))
  have htr := norm_le_norm_sub_add (qLFunction ξ z) (qLFunction ξ w)
  refine (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ h1 (by decide : 36 ≤ 44))).trans ?_
  have hg := frac_gap h.large (by decide : 35 < 36)
  rw [show (5 : ℝ) / B ^ 36 = 5 * (1 / B ^ 36) by ring] at hg
  linarith only [hl,hdif,htr,hg,show 0 < 1 / B ^ 36 by positivity]

end Seven
end
end

section
/- Uniform estimates for arbitrary derivative order. This is the Cauchy
   argument of CMGold.SWDerivative, with the radius, factorial and height
   dependence kept explicit. The Cauchy lemma is from CosetLograngeAp. -/

open NumberField CMGold Complex OAI.LargePrimeGaps
open scoped Classical
noncomputable section
namespace Seven

variable {K : Type} [Field K] [NumberField K]
variable {B D E δ σ t : ℝ} {ξ : IdealChar K}

lemma WeakScale.enlarge (h : WeakScale K δ B) {V : ℝ} (hv : B ≤ V) :
    WeakScale K δ V := by
  obtain ⟨A, ha, hz, hb⟩ := h.pole
  exact ⟨h.pos,h.half,h.large.trans hv,
    (one_div_le_one_div_of_le (by linarith only [h.large]) hv).trans h.gap,
    A, ha, hz, hb.trans hv⟩

private lemma WeakScale.riesz_local (h : WeakScale K δ B) (r : RayInput ξ δ D B)
    (c : CountPower K δ E) (he : E ≤ B)
    (hd : E ≤ D) (hn : D * (2 * |t| + 6) ≤ Real.exp (B/2 * δ))
    (hσ : 1 ≤ σ) (hσ' : σ ≤ 2) (n : ℕ) :
    ‖iteratedDeriv n (logRiesz (qLFunction ξ)) ((σ : ℂ) + I * t)‖ ≤
      (n.factorial : ℝ) * 32 * B ^ (49*n + 48) / (|t| + 2)^2 := by
  let z := (σ : ℂ) + I * t
  have hB : 0 < B := by linarith only [h.large]
  have h1 : 1 ≤ B := by linarith only [h.large]
  have hz : 1 ≤ z.re := by simpa [z] using hσ
  have hzn : ‖z‖ ≤ 2 + |t| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_I,one_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans hσ)]
    exact add_le_add hσ' le_rfl
  let d := 1 / B ^ 49
  have hdp : 0 < d := by dsimp [d]; positivity
  have hkd : B ^ 4 * d ≤ 1 / B ^ 44 / 2 := by
    dsimp [d]
    field_simp
    linarith only [h.large]
  have hgap : d ≤ 1 / B / 2 := by
    refine (le_mul_of_one_le_left hdp.le (one_le_pow₀ (n := 4) h1)).trans
      (hkd.trans (div_le_div_of_nonneg_right
        (one_div_le_one_div_of_le hB (le_self_pow₀ h1 (by decide))) (by norm_num)))
  have hd1 : d ≤ 1/4 := by linarith only [hgap,h.gap,h.half]
  have hre : ∀ w ∈ Metric.closedBall z (d / (1 : ℝ) ^ 2), 1 - 1 / B / 2 ≤ w.re := by
    intro w hw
    have ht := re_le_norm (z - w)
    rw [sub_re, ← dist_eq_norm, dist_comm] at ht
    rw [one_pow,div_one,Metric.mem_closedBall] at hw
    linarith only [hz,ht,hw,hgap]
  have ha : ∀ w ∈ Metric.closedBall z (d / (1 : ℝ) ^ 2), AnalyticAt ℂ (qLFunction ξ) w := by
    intro w hw
    exact qLFunction_analyticAt h.pos h.half r.one r.bound
      (by linarith only [hre w hw,h.gap,h.pos])
  have hb : ∀ w ∈ Metric.closedBall z (d / (1 : ℝ) ^ 2),
      ‖deriv (qLFunction ξ) w‖ ≤ B ^ 4 * 1 * 1 := by
    intro w hw
    rw [mul_one,mul_one]
    refine h.derivative r.norm r.one r.bound (hre w hw)
      ((mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans r.one)).trans hn)
    have ht : ‖w‖ ≤ dist w z + ‖z‖ := by simpa [dist_eq_norm] using norm_add_le (w - z) z
    rw [one_pow,div_one,Metric.mem_closedBall] at hw
    linarith only [ht,hw,hzn,hd1,abs_nonneg t]
  have hl : 1 / B ^ 44 * 1 / 1 ≤ ‖qLFunction ξ z‖ := by
    rw [mul_one, div_one]
    exact h.ray_lower r c he hd hn hσ hσ'
  have hh := logRiesz_power_bound n (le_refl (1:ℝ)) zero_lt_one (by positivity)
    (by positivity) hdp hd1 hkd hz ha hb hl
  have him : z.im = t := by simp [z]
  rw [him, one_pow, mul_one] at hh
  refine hh.trans_eq ?_
  rw [pow_add, pow_mul]
  dsimp [d]
  rw [div_pow,one_pow,div_div_eq_mul_div,div_one,div_div_eq_mul_div,div_one]
  ring

private lemma riesz_height {k : ℕ} (hk : 0 < k) (hδ : 0 < δ)
    (hB : 0 < B) (hb : 4 * (k : ℝ) ≤ B * δ) (hD : 0 < D)
    (hn : D * 3 ≤ Real.exp (B/2 * δ)) (t : ℝ) :
    ∃ U : ℝ, B ≤ U ∧ D * (2 * |t| + 6) ≤ Real.exp (U/2 * δ) ∧
      U ^ k = B ^ k * (|t| + 2) ^ (1/2 : ℝ) := by
  let T := |t| + 2
  let ε := 1 / (2 * (k : ℝ))
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hT : 1 ≤ T := by dsimp [T]; linarith only [abs_nonneg t]
  have ht0 := zero_lt_one.trans_le hT
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hu := Real.one_le_rpow hT hε.le
  refine ⟨B * T ^ ε, le_mul_of_one_le_right hB.le hu, ?_, ?_⟩
  · have he : Real.log T * ε + 1 ≤ T ^ ε := by
      rw [Real.rpow_def_of_pos ht0]
      exact Real.add_one_le_exp _
    have hx : 1 ≤ ε * (B/2 * δ) := by
      dsimp [ε]; field_simp; linarith only [hb]
    have hlog : Real.log T ≤ Real.log T * (ε * (B/2 * δ)) :=
      le_mul_of_one_le_right (Real.log_nonneg hT) hx
    have hhi : B/2 * δ + Real.log T ≤ B * T ^ ε / 2 * δ := by
      linarith only [hlog, mul_le_mul_of_nonneg_right he
        (show 0 ≤ B/2 * δ by positivity)]
    refine le_trans ?_ (Real.exp_le_exp.mpr hhi)
    rw [Real.exp_add, Real.exp_log ht0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hn ht0.le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by dsimp [T]; linarith only [abs_nonneg t]) hD.le
  · rw [mul_pow, ← Real.rpow_mul_natCast ht0.le,
      show ε * (k : ℝ) = 1 / 2 by dsimp [ε]; field_simp]

theorem WeakScale.riesz_derivative (h : WeakScale K δ B) (r : RayInput ξ δ D B)
    (c : CountPower K δ E) (he : E ≤ B) (hd : E ≤ D)
    (hn : D * 3 ≤ Real.exp (B/2 * δ)) {n : ℕ}
    (hb : 4 * ((49*n + 48 : ℕ) : ℝ) ≤ B * δ) (hσ : 1 ≤ σ) (hσ' : σ ≤ 2) (t : ℝ) :
    ‖iteratedDeriv n (logRiesz (qLFunction ξ)) ((σ : ℂ) + I * t)‖ ≤
      (n.factorial : ℝ) * 32 * B ^ (49*n + 48) * (|t| + 2) ^ (-(3/2:ℝ)) := by
  have hB : 0 < B := by linarith only [h.large]
  obtain ⟨U,hu,hv,hk⟩ := riesz_height (by omega) h.pos hB hb
    (zero_lt_one.trans_le r.one) hn t
  refine ((h.enlarge hu).riesz_local (r.enlarge hB hu) c (he.trans hu) hd hv
    hσ hσ' n).trans_eq ?_
  have ht : 0 < |t| + 2 := by positivity
  rw [hk, show -(3/2:ℝ) = 1/2 - 2 by norm_num, Real.rpow_sub ht, Real.rpow_two]
  ring

structure RayData (ξ : IdealChar K) (δ D E B : ℝ) : Prop where
  scale : WeakScale K δ B
  ray : RayInput ξ δ D B
  count : CountPower K δ E
  base : E ≤ B
  major : E ≤ D
  small : D * 3 ≤ Real.exp (B/2 * δ)

lemma RayData.enlarge (h : RayData ξ δ D E B) {V : ℝ} (hv : B ≤ V) :
    RayData ξ δ D E V := by
  have hb : 0 < B := by linarith only [h.scale.large]
  refine ⟨h.scale.enlarge hv,h.ray.enlarge hb hv,h.count,h.base.trans hv,h.major,
    h.small.trans (Real.exp_le_exp.mpr ?_)⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [hv]) h.scale.pos.le

lemma RayData.analytic (h : RayData ξ δ D E B) {s : ℂ} (hs : 1 ≤ s.re) (hs' : s.re ≤ 2) :
    AnalyticAt ℂ (logRiesz (qLFunction ξ)) s := by
  have hδ := h.scale.pos
  have hf := qLFunction_analyticAt hδ h.scale.half h.ray.one h.ray.bound
    (s := s) (by linarith only [hδ,hs])
  have hb : 0 < B := by linarith only [h.scale.large]
  have hk : 4 * ((1:ℕ):ℝ) ≤ B * δ := by
    have hgap := h.scale.gap
    rw [div_le_div_iff₀ hb (by norm_num : (0:ℝ)<2)] at hgap
    obtain ⟨A,hA,_,hle⟩ := h.scale.pole
    have hu : 2 / δ * 9 ≤ B := by linarith only [hle,hA]
    rw [div_mul_eq_mul_div,div_le_iff₀ hδ] at hu
    norm_num; linarith only [hu]
  obtain ⟨U,hu,hv,_⟩ := riesz_height (by decide) hδ hb hk
    (zero_lt_one.trans_le h.ray.one) h.small s.im
  have hU := h.enlarge hu
  have hl := hU.scale.ray_lower hU.ray h.count hU.base h.major hv hs hs'
  rw [mul_comm I, re_add_im] at hl
  have hne := norm_pos_iff.mp (lt_of_lt_of_le
    (by have := hb.trans_le hu; positivity) hl)
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s + 1 ≠ 0 := fun he => by
    have := congrArg Complex.re he; simp at this; linarith only [this,hs]
  unfold logRiesz
  exact ((hf.deriv.neg.div hf hne).div (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
    (mul_ne_zero hs0 hs1))

end Seven
end
end

section
/- Mellin inversion and vertical normalization adapted from
   CMGold.SWRiesz and zc635, QGold5SiegelWalfisz1 (Apache-2.0).
   The differentiation order is allowed to grow with the modulus. -/

open NumberField CMGold Complex Filter Topology MeasureTheory OAI.LargePrimeGaps
open scoped Classical FourierTransform
noncomputable section
namespace Seven

variable {K : Type} [Field K] [NumberField K]
variable {B D E δ σ : ℝ} {ξ : IdealChar K}

private def qLogRieszVertical (ξ : Ideal (𝓞 K) →*₀ ℂ) (σ t : ℝ) : ℂ :=
  OAI.LargePrimeGaps.logRiesz (qLFunction ξ) ((σ : ℂ) + 2 * Real.pi * t * I)

private lemma qLogRieszVertical_contDiff (h : RayData ξ δ D E B)
    {σ : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2) : ContDiff ℝ ⊤ (qLogRieszVertical ξ σ) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ))
      ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := fun t =>
    h.analytic (by simpa) (by simpa)
  convert OAI.LargePrimeGaps.vertical_contDiff h using 1
  ext t; dsimp only [qLogRieszVertical]; congr 1; ring

private lemma qLogRieszVertical_iteratedDeriv (h : RayData ξ δ D E B)
    {σ : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (qLogRieszVertical ξ σ) t =
      ((2 : ℂ) * Real.pi * I) ^ n *
        iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) ((σ : ℂ) + 2 * Real.pi * t * I) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ))
      ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := fun t =>
    h.analytic (by simpa) (by simpa)
  have heq : qLogRieszVertical ξ σ =
      fun t : ℝ => OAI.LargePrimeGaps.logRiesz (qLFunction ξ) ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := by
    ext t; dsimp only [qLogRieszVertical]; congr 1; ring
  simpa only [heq, mul_assoc, mul_comm, mul_left_comm] using
    congrFun (OAI.LargePrimeGaps.vertical_iteratedDeriv h n) t


def rayCost (n : ℕ) (B : ℝ) : ℝ :=
  (2*Real.pi)^n * ((n.factorial:ℝ) * 32 * B ^ (49*n + 48))

private lemma RayData.vertical (h : RayData ξ δ D E B) {n : ℕ}
    (hb : 4 * ((49*n + 48 : ℕ) : ℝ) ≤ B * δ)
    (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2) (t : ℝ) :
    ‖iteratedDeriv n (qLogRieszVertical ξ σ) t‖ ≤ rayCost n B * decayMajorant t := by
  have hB : 0 < B := by linarith only [h.scale.large]
  have heq : (σ : ℂ) + 2 * Real.pi * t * I = (σ : ℂ) + I * ((2 * Real.pi * t : ℝ) : ℂ) := by
    push_cast; ring
  rw [qLogRieszVertical_iteratedDeriv h hσ hσ2 n t, norm_mul, norm_pow, heq,
    show ‖(2 : ℂ) * Real.pi * I‖ = 2 * Real.pi by simp [abs_of_pos Real.pi_pos]]
  have ht : (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ)) ≤ decayMajorant t := by
    dsimp [decayMajorant]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    norm_num
    nlinarith only [abs_nonneg t, Real.pi_gt_three]
  rw [rayCost,mul_assoc ((2*Real.pi)^n)]
  exact mul_le_mul_of_nonneg_left
    ((h.scale.riesz_derivative h.ray h.count h.base h.major h.small hb hσ hσ2 _).trans
      (mul_le_mul_of_nonneg_left ht (by positivity))) (by positivity)

private lemma RayData.integrable (h : RayData ξ δ D E B)
    (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2) (n : ℕ) :
    Integrable (iteratedDeriv n (qLogRieszVertical ξ σ)) := by
  let U := max B (4 * ((49*n + 48 : ℕ) : ℝ) / δ)
  have hu : 4 * ((49*n + 48 : ℕ) : ℝ) ≤ U * δ :=
    (div_le_iff₀ h.scale.pos).mp (le_max_right _ _)
  exact integrable_of_decay_bound
    ((qLogRieszVertical_contDiff h hσ hσ2).continuous_iteratedDeriv n (by simp))
    ((h.enlarge (le_max_left _ _)).vertical hu hσ hσ2)

def rayConstant : ℝ := |∫ t, decayMajorant t| + 1

lemma rayConstant_pos : 0 < rayConstant := by unfold rayConstant; positivity

private lemma RayData.mellin (h : RayData ξ δ D E B) {n : ℕ}
    (hb : 4 * ((49*n + 48 : ℕ) : ℝ) ≤ B * δ)
    (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2) {x : ℝ} (hx : 1 < x) :
    ‖mellinInv σ (logRiesz (qLFunction ξ)) (1 / x)‖ ≤
      rayCost n B * rayConstant * x ^ σ / (Real.log x)^n := by
  have hx0 := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have hB : 0 < B := by linarith only [h.scale.large]
  have hg := qLogRieszVertical_contDiff h hσ hσ2
  have hj : (∫ t, ‖iteratedDeriv n (qLogRieszVertical ξ σ) t‖) ≤ rayCost n B * rayConstant := by
    refine (integral_norm_le_of_decay_bound
      (hg.continuous_iteratedDeriv n (by simp)) (h.vertical hb hσ hσ2)).trans ?_
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one)) (by unfold rayCost; positivity)
  have hf := fourierInv_decay hg (h.integrable hσ hσ2) n hj (u := Real.log x)
    (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.2 hx0), norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.2 hx0),
    show -(Real.log (1 / x)) = Real.log x by simp]
  change (1 / x) ^ (-σ) * ‖𝓕⁻ (qLogRieszVertical ξ σ) (Real.log x)‖ ≤ _
  rw [one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, neg_neg]
  rw [abs_of_pos hlog] at hf
  exact (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ x ^ σ)).trans_eq (by ring)

private lemma qPrimeRiesz_mellinInv {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    OAI.LargePrimeGaps.rieszSum (qPrimeCoeff ξ) x =
      mellinInv σ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) (1 / x) := by
  have hf_eq : ∀ t : ℝ,
      LSeries (qPrimeCoeff ξ) ((σ : ℂ) + t * I) / (((σ : ℂ) + t * I) * (((σ : ℂ) + t * I) + 1)) =
        OAI.LargePrimeGaps.logRiesz (qLFunction ξ) ((σ : ℂ) + t * I) := by
    intro t
    have hre : (1 : ℝ) < ((σ : ℂ) + t * I).re := by simp [hσ]
    have hev : qLFunction ξ =ᶠ[𝓝 ((σ : ℂ) + t * I)] LSeries (qDirCoeff ξ) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show ((σ : ℂ) + t * I) ∈ {z : ℂ | (1 : ℝ) < z.re} from hre)] with z hz
      exact qLFunction_eq_LSeries hξ hz
    dsimp only [OAI.LargePrimeGaps.logRiesz]
    rw [hev.deriv_eq, qLFunction_eq_LSeries hξ hre, LSeries_qPrimeCoeff_eq_neg_logDeriv hξ hre]
  rw [← OAI.LargePrimeGaps.rieszSum_mellinInv hσ.le hx (qPrimeCoeff ξ)
    (LSeriesSummable_qPrimeCoeff hξ (by simpa using hσ))]
  unfold mellinInv
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [hf_eq t]


theorem RayData.weighted (h : RayData ξ δ D E B) {n : ℕ}
    (hb : 4 * ((49*n + 48 : ℕ) : ℝ) ≤ B * δ)
    {x : ℝ} (hx : 1 < x) (hL : 1 ≤ Real.log x) :
    ‖weightedPrefix (qPrimeCoeff ξ) x‖ ≤
      rayCost n B * rayConstant * Real.exp 1 * x ^ 2 / (Real.log x)^n := by
  have hx0 := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have hσ : 1 < 1 + 1 / Real.log x := by linarith only [one_div_pos.2 hlog]
  have hσ2 : 1 + 1 / Real.log x ≤ 2 := by
    have : 1 / Real.log x ≤ 1 := (div_le_one hlog).2 hL
    linarith only [this]
  rw [weightedPrefix_eq_mul_rieszSum _ hx0, qPrimeRiesz_mellinInv h.ray.norm hσ hx0,
    norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  refine (mul_le_mul_of_nonneg_left (h.mellin hb hσ.le hσ2 hx) hx0.le).trans_eq ?_
  rw [rpow_one_add_inv_log hx]; ring

end Seven
end
end

section
/- Removing the triangular weight. The elementary coefficient bound and
   unsmoothing argument are from CMGold.SWRiesz and CosetLograngeAp. -/

open NumberField CMGold OAI.LargePrimeGaps
open scoped Classical
noncomputable section
namespace Seven

variable {K : Type} [Field K] [NumberField K]
variable {B D E δ Q : ℝ} {ξ : IdealChar K}

private lemma RayData.weighted_le (h : RayData ξ δ D E B) {n : ℕ}
    (hb : 4 * ((49*n + 48 : ℕ) : ℝ) ≤ B * δ)
    {x : ℝ} (hx : 1 < x) (hL : 1 ≤ Real.log x) (hq : 0 < Q)
    (hcost : rayCost n B * rayConstant * Real.exp 1 * Q^2 ≤ (Real.log x)^n) :
    ‖weightedPrefix (qPrimeCoeff ξ) x‖ ≤ x ^ 2 / Q ^ 2 := by
  refine (h.weighted hb hx hL).trans ?_
  rw [div_le_div_iff₀ (pow_pos (Real.log_pos hx) _) (by positivity)]
  exact (show rayCost n B * rayConstant * Real.exp 1 * x ^ 2 * Q^2 =
    x ^ 2 * (rayCost n B * rayConstant * Real.exp 1 * Q^2) by ring).trans_le
    (mul_le_mul_of_nonneg_left hcost (sq_nonneg _))

theorem RayData.psi (h : RayData ξ δ D E B) {n : ℕ}
    (hb : 4 * ((49*n + 48 : ℕ) : ℝ) ≤ B * δ)
    {X : ℕ} (hX : 2 ≤ X) (hL : 1 ≤ Real.log (X : ℝ)) (hq : 1 ≤ Q) (hqX : Q ≤ X)
    (hcost : rayCost n B * rayConstant * Real.exp 1 * Q^2 ≤ (Real.log (X : ℝ))^n) :
    ‖∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I‖ ≤
      (5 + 4 * (deg K : ℝ) * Real.log (X : ℝ)) * X / Q := by
  let x := (X : ℝ)
  let L := Real.log x
  let u := x / Q
  have hx2 : 2 ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx1 : 1 < x := by linarith only [hx2]
  have hx := zero_lt_one.trans hx1
  have hl0 : 0 < L := Real.log_pos hx1
  have hq0 := zero_lt_one.trans_le hq
  have hu : 0 < u := div_pos hx hq0
  have hu1 : 1 ≤ u := (one_le_div hq0).mpr hqX
  have hux : u ≤ x := div_le_self hx.le hq
  have hy : 1 < x + u := by linarith only [hx1,hu]
  have hy2 : x + u ≤ 2 * x := by linarith only [hux]
  have hLy : L ≤ Real.log (x + u) := Real.log_le_log hx (by linarith only [hu])
  have hLy2 : Real.log (x + u) ≤ 2 * L := by
    calc
      _ ≤ Real.log (x^2) := Real.log_le_log (by linarith only [hy]) (by nlinarith only [hx2,hy2])
      _ = _ := by rw [Real.log_pow]; dsimp [L]
  have hEx := h.weighted_le hb hx1 hL hq0 hcost
  have hEy : ‖weightedPrefix (qPrimeCoeff ξ) (x + u)‖ ≤ (2*x)^2 / Q^2 := by
    refine (h.weighted_le hb hy (hL.trans hLy) hq0
      (hcost.trans (pow_le_pow_left₀ hl0.le hLy _))).trans ?_
    gcongr
  have hcoeff : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, ‖qPrimeCoeff ξ n‖ ≤ 2 * (deg K : ℝ) * L := by
    intro n hn
    have hn0 : 0 < (n : ℝ) := by
      have := (Finset.mem_Ioc.1 hn).1
      exact_mod_cast (by omega : 0 < n)
    have hnx : (n : ℝ) ≤ x + u := (Nat.le_floor_iff
      (by linarith only [hy])).1 (Finset.mem_Ioc.1 hn).2
    have h1 := norm_qPrimeCoeff_le h.ray.norm n
    have h2 : Real.log (n : ℝ) ≤ 2 * L := (Real.log_le_log hn0 hnx).trans hLy2
    linarith only [h1, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (deg K))]
  have ht := prefix_unsmoothing hx.le hu (show 0 ≤ 2 * (deg K : ℝ) * L by positivity)
    (qPrimeCoeff ξ) 0 hcoeff
  have hn : ⌊x⌋₊ = X := Nat.floor_natCast _
  simp only [zero_mul, sub_zero, norm_zero, zero_div, add_zero, hn] at ht
  have heq : ∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I = ∑ n ∈ Finset.Ioc 0 X, qPrimeCoeff ξ n := by
    rw [sum_idealBall_eq_sum_norm, show Finset.Icc 1 X = Finset.Ioc 0 X from
      Finset.Icc_succ_left_eq_Ioc _ _]
    rfl
  rw [heq]
  refine ht.trans ?_
  have htail : (u + 1) * (2 * (deg K : ℝ) * L) ≤ 4 * (deg K : ℝ) * u * L := by
    linarith only [mul_le_mul_of_nonneg_right hu1 (show 0 ≤ (deg K : ℝ) * L by positivity)]
  refine (add_le_add (div_le_div_of_nonneg_right (add_le_add hEy hEx) hu.le) htail).trans_eq ?_
  change ((2*x)^2 / Q^2 + x^2 / Q^2) / u + 4 * (deg K : ℝ) * u * L =
    (5 + 4 * (deg K : ℝ) * L) * x / Q
  dsimp [u]; field_simp; ring

end Seven
end
end

section
open NumberField CMGold Filter
open scoped Classical
noncomputable section
namespace Seven

variable {K : Type} [Field K] [NumberField K]
variable {B D E δ : ℝ} {ξ : IdealChar K}

structure PrimeScale (K : Type) [Field K] [NumberField K] (δ B : ℝ) : Prop where
  weak : WeakScale K δ B
  pi : 2 * Real.pi ≤ B
  cost : 32 * rayConstant * Real.exp 1 ≤ B

lemma primeScale_eventually (K : Type) [Field K] [NumberField K]
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∀ᶠ B : ℝ in atTop, PrimeScale K δ B := by
  filter_upwards [weakScale_eventually K hδ hδ',eventually_ge_atTop (2*Real.pi),
    eventually_ge_atTop (32*rayConstant*Real.exp 1)] with B h1 h2 h3
  exact ⟨h1,h2,h3⟩

private lemma PrimeScale.cost_le (h : PrimeScale K δ B)
    {n : ℕ} (hn : 48 ≤ n) (hb : (n:ℝ) ≤ B) :
    rayCost n B * rayConstant * Real.exp 1 * (B^n)^2 ≤ (B^55)^n := by
  have h1 : 1 ≤ B := by linarith only [h.weak.large]
  have h0 := zero_lt_one.trans_le h1
  have hfact : (n.factorial:ℝ) ≤ B ^ n := by
    calc
      _ ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ B^n := pow_le_pow_left₀ (by positivity) hb _
  have hp := pow_le_pow_left₀ (show 0 ≤ 2 * Real.pi by positivity) h.pi n
  have hc := h.cost.trans (le_self_pow₀ h1 (show n ≠ 0 by omega))
  have hm := pow_le_pow_right₀ h1 (show 49*n + 48 ≤ 50*n by omega)
  have hC := rayConstant_pos
  calc
    _ = (2 * Real.pi)^n * n.factorial * (32 * rayConstant * Real.exp 1) *
        B ^ (49*n+48) * (B^n)^2 := by unfold rayCost; ring
    _ ≤ B^n * B^n * B^n * B^(50*n) * (B^n)^2 := by gcongr
    _ = (B^55)^n := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      congr 1; omega

theorem RayData.psi_scaled (h : RayData ξ δ D E B) (hs : PrimeScale K δ B)
    {n X : ℕ} (hn : 48 ≤ n) (hb : 200 * (n:ℝ) ≤ B * δ) (hX : 2 ≤ X)
    (hL : B ^ 55 ≤ Real.log (X : ℝ)) :
    ‖∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I‖ ≤
      (5 + 4 * (deg K : ℝ) * Real.log (X : ℝ)) * X / B^n := by
  have h1 : 1 ≤ B := by linarith only [h.scale.large]
  have h0 := zero_lt_one.trans_le h1
  have hN : 48 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnb : (n:ℝ) ≤ B := by
    linarith only [hN,hb,mul_le_mul_of_nonneg_left h.scale.half h0.le]
  have hn' : 4 * ((49*n + 48 : ℕ) : ℝ) ≤ B * δ := by push_cast; linarith only [hb,hN]
  have hqX : B ^ n ≤ X := by
    have hx : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    apply (Real.log_le_log_iff (by positivity) hx).mp
    rw [Real.log_pow]
    calc
      _ ≤ B * B := mul_le_mul hnb (by linarith only [Real.log_le_sub_one_of_pos h0])
        (Real.log_nonneg h1) h0.le
      _ ≤ B^55 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by decide)
      _ ≤ _ := hL
  exact h.psi hn' hX ((one_le_pow₀ h1).trans hL) (one_le_pow₀ h1) hqX
    ((hs.cost_le hn hnb).trans (pow_le_pow_left₀ (by positivity) hL _))

/- The following uses the constant mode of CMGold.LatticeCancel and
   the character descent of CMGold.ModeTransfer. Only finite characters
   that are trivial on all global units need to be considered. -/
private lemma dir_bound_finite {C : ℝ} {k : ℕ} (hl : LatticeBound K δ C k)
    {d : 𝓞 K} (hd : d ≠ 0) {χ : QChar d} (hχ : χ ≠ 1)
    (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    (he : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x) :
    DirBound ξ δ ((C + dedekindZeta_residue K) * (nrm d : ℝ)^k) := by
  have hg : GoodMode (fun _ : Arch K => (1 : ℂ)) 1 := {
    one_le := le_rfl
    norm := fun _ _ => norm_one
    mul := fun _ _ => (one_mul _).symm
    scale := fun _ _ _ _ => rfl
    lip := by intro x y r hr _ _; rw [sub_self,norm_zero]; positivity }
  have hb := hl.2 hd hg (Or.inl hχ) ξ hξ (fun x hx => by rw [he x hx,mul_one])
  rw [mul_one] at hb
  intro N hN
  exact (hb N hN).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (dedekindZeta_residue_pos K).le)
      (by positivity)) (by positivity))

variable [IsPrincipalIdealRing (𝓞 K)] {C : ℝ} {k : ℕ} {d : 𝓞 K}

omit [IsPrincipalIdealRing (𝓞 K)] in
private lemma principal_scale_le (hC : 1 ≤ C) (hd : d ≠ 0) (k : ℕ) :
    C + dedekindZeta_residue K ≤ (C + dedekindZeta_residue K) * (nrm d : ℝ)^k := by
  have hn : (1:ℝ) ≤ nrm d := by exact_mod_cast Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd)
  exact le_mul_of_one_le_right (by linarith only [hC,dedekindZeta_residue_pos K])
    (one_le_pow₀ hn)

theorem PrimeScale.exceptions (h : PrimeScale K δ B)
    (hC : 1 ≤ C) (hl : LatticeBound K δ C k) (hd : d ≠ 0)
    (hn : (C + dedekindZeta_residue K) * (nrm d : ℝ)^k * 5 ≤ Real.exp (B/2 * δ)) :
    Set.Subsingleton {χ : QChar d | Exceptional B χ} := by
  have he : 1 ≤ C + dedekindZeta_residue K :=
    hC.trans (le_add_of_nonneg_right (dedekindZeta_residue_pos K).le)
  refine h.weak.exceptional_subsingleton ?_ hd (he.trans (principal_scale_le hC hd k)) hn
  intro d' hd' χ hχ hχ₂ ξ hx
  exact dir_bound_finite hl hd' hχ (realIdeal_of_quadratic hχ₂ hx).norm_le hx

/-- Uniform finite-ray prime-power estimate at a common modulus, with
    at most one real character excluded by PrimeScale.exceptions. -/
theorem PrimeScale.ray_psi (h : PrimeScale K δ B)
    (hC : 1 ≤ C) (hl : LatticeBound K δ C k) (hbase : C + dedekindZeta_residue K ≤ B)
    (hd : d ≠ 0)
    (hn : (C + dedekindZeta_residue K) * (nrm d : ℝ)^k * 5 ≤ Real.exp (B/2 * δ))
    {χ : QChar d} (hχ : χ ≠ 1) (hu : ∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) = 1)
    (hx : ¬Exceptional B χ)
    {n X : ℕ} (hord : 48 ≤ n) (hb : 200 * (n:ℝ) ≤ B * δ) (hX : 2 ≤ X)
    (hL : B ^ 55 ≤ Real.log (X : ℝ)) :
    ‖∑ I ∈ idealBall K X, (vm I : ℂ) * qCharEval χ (gen I)‖ ≤
      (5 + 4 * (deg K : ℝ) * Real.log (X : ℝ)) * X / B^n := by
  obtain ⟨ξ,hξ,heval⟩ := exists_charIdeal hd χ (fun _ => 1) (fun _ _ => norm_one)
    (fun _ _ => (one_mul _).symm) (fun u => by rw [hu u,mul_one])
  simp only [mul_one] at heval
  let E := C + dedekindZeta_residue K
  let D := E * (nrm d : ℝ)^k
  have hE : 1 ≤ E := hC.trans (le_add_of_nonneg_right (dedekindZeta_residue_pos K).le)
  have hD : E ≤ D := principal_scale_le hC hd k
  have hD1 := hE.trans hD
  have hr : RayInput ξ δ D B := by
    refine ⟨hξ,hD1,dir_bound_finite hl hd hχ hξ heval,?_⟩
    by_cases hsq : χ ^ 2 = 1
    · exact Or.inr ⟨realIdeal_of_quadratic hsq heval,
        le_of_not_ge (fun hs => hx ⟨hχ,hsq,ξ,heval,hs⟩)⟩
    · left
      apply dir_bound_finite hl hd hsq
      · intro I
        change ‖ξ I * ξ I‖ ≤ 1
        rw [norm_mul]
        exact (mul_le_mul (hξ _) (hξ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · intro x hx
        change ξ (spanI x) * ξ (spanI x) = qCharEval (χ^2) x
        rw [heval x hx, ← sq, qCharEval, qCharEval, MulChar.pow_apply' χ (by decide : 2 ≠ 0)]
  have hh : RayData ξ δ D E B :=
    ⟨h.weak, hr, countPower_of_card h.weak.pos h.weak.half hC hl.1, hbase, hD,
      (mul_le_mul_of_nonneg_left (by norm_num : (3:ℝ) ≤ 5) (zero_le_one.trans hD1)).trans hn⟩
  have hs : (∑ I ∈ idealBall K X, (vm I : ℂ) * qCharEval χ (gen I)) =
      ∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I := by
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [← heval _ (gen_ne_zero (mem_idealBall.mp hI).1), spanI_gen]
  rw [hs]
  exact hh.psi_scaled h hord hb hX hL

end Seven
end
end

section
/- The proper-power count adapts CMGold.PrimePowers to ideals in a
   norm interval. Only the number of ideals in the square-root ball
   is used, with no multiplicity from associates. -/
open NumberField CMGold Filter
open scoped Classical
noncomputable section
namespace Seven

variable {K : Type} [Field K] [NumberField K]
variable {X Y : ℕ}

def rayPrimes (K : Type) [Field K] [NumberField K] (Y X : ℕ) : Finset (Ideal (𝓞 K)) :=
  (idealBall K X).filter fun I => Prime I ∧ Y < Ideal.absNorm I

def powerMass (K : Type) [Field K] [NumberField K] (X : ℕ) : ℝ :=
  ((idealBall K X.sqrt).card:ℝ) * ((Nat.log 2 X:ℝ) + 1) * Real.log (X:ℝ)

private lemma prime_power_count (K : Type) [Field K] [NumberField K] (X : ℕ) :
    ((idealBall K X).filter fun I => ¬ Prime I ∧ vm I ≠ 0).card ≤
      (idealBall K X.sqrt).card * (Nat.log 2 X + 1) := by
  let S := ((idealBall K X.sqrt) ×ˢ Finset.range (Nat.log 2 X + 1)).image (fun p => p.1 ^ p.2)
  have hs : S.card ≤ (idealBall K X.sqrt).card * (Nat.log 2 X + 1) := by
    exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range])
  refine le_trans (Finset.card_le_card ?_) hs
  intro I hI
  obtain ⟨hi, hn, hv⟩ := Finset.mem_filter.mp hI
  have hp : IsPrimePow I := by
    by_contra h; exact hv (by rw [vm, dite_eq_right h])
  obtain ⟨P,k,hP,hk,he⟩ := hp
  have hk2 : 2 ≤ k := by
    have hk1 : k ≠ 1 := fun hk1 => hn (by rw [← he,hk1,pow_one]; exact hP)
    omega
  have hPN : Ideal.absNorm P ^ k ≤ X := by
    rw [← map_pow,he]; exact (mem_idealBall.mp hi).2
  refine Finset.mem_image.mpr ⟨(P,k),Finset.mem_product.mpr ⟨mem_idealBall.mpr
    ⟨hP.ne_zero,?_⟩, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)⟩,he⟩
  · rw [Nat.le_sqrt, ← sq]
    exact (Nat.pow_le_pow_right (absNorm_pos hP.ne_zero) hk2).trans hPN
  · exact Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left (two_le_absNorm_of_prime hP) k).trans hPN)

theorem rayPrimes_power_error (hY : Y ≤ X)
    (f : Ideal (𝓞 K) → ℂ) (hf : ∀ I, ‖f I‖ ≤ 1) :
    ‖((∑ I ∈ idealBall K X, (vm I : ℂ) * f I) -
        ∑ I ∈ idealBall K Y, (vm I : ℂ) * f I) -
      ∑ I ∈ rayPrimes K Y X, (vm I : ℂ) * f I‖ ≤ powerMass K X := by
  let S := idealBall K X \ idealBall K Y
  have hsub : idealBall K Y ⊆ idealBall K X := by
    intro I hi
    obtain ⟨h1,h2⟩ := mem_idealBall.mp hi
    exact mem_idealBall.mpr ⟨h1,h2.trans hY⟩
  have hs : rayPrimes K Y X ⊆ S := by
    intro I hi
    obtain ⟨hx,_,hy⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_sdiff.mpr ⟨hx, fun h => hy.not_ge (mem_idealBall.mp h).2⟩
  let T := (S \ rayPrimes K Y X).filter (fun I => vm I ≠ 0)
  have ht : T ⊆ (idealBall K X).filter (fun I => ¬ Prime I ∧ vm I ≠ 0) := by
    intro I hi
    obtain ⟨hi,hv⟩ := Finset.mem_filter.mp hi
    obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hx,hy⟩ := Finset.mem_sdiff.mp hin
    refine Finset.mem_filter.mpr ⟨hx,fun hp => hout (Finset.mem_filter.mpr
      ⟨hx,hp,lt_of_not_ge (fun h => hy (mem_idealBall.mpr ⟨(mem_idealBall.mp hx).1,h⟩))⟩),hv⟩
  rw [← Finset.sum_sdiff_eq_sub hsub, ← Finset.sum_sdiff_eq_sub hs]
  have he : (∑ I ∈ S \ rayPrimes K Y X, (vm I:ℂ) * f I) = ∑ I ∈ T, (vm I:ℂ) * f I := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro I hI hh
    have hv : vm I = 0 := by_contra fun hn => hh (Finset.mem_filter.mpr ⟨hI,hn⟩)
    simp [hv]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ T, Real.log (X:ℝ) := by
      refine Finset.sum_le_sum fun I hi => ?_
      obtain ⟨hne,hle⟩ := mem_idealBall.mp (Finset.mem_filter.mp (ht hi)).1
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (vm_nonneg _)]
      exact (mul_le_of_le_one_right (vm_nonneg _) (hf I)).trans
        ((vm_le_log_absNorm _).trans (Real.log_le_log
          (by exact_mod_cast absNorm_pos hne) (by exact_mod_cast hle)))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,powerMass]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_card ht).trans (prime_power_count K X))
        (Real.log_natCast_nonneg X)

theorem powerMass_eventually (K : Type) [Field K] [NumberField K] :
    ∀ᶠ X : ℕ in atTop, powerMass K X ≤ (X:ℝ) ^ (3/4:ℝ) := by
  obtain ⟨C,hc⟩ := (tendsto_card_idealBall_div K).bddAbove_range
  let A := max 1 C
  have ha : 1 ≤ A := le_max_left _ _
  have ha0 := zero_lt_one.trans_le ha
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (A * (1 / Real.log 2 + 1)))
  have hp := tendsto_natCast_atTop_atTop.eventually
    (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 3 (by norm_num : 0 < (1/4:ℝ)))
  filter_upwards [eventually_ge_atTop 2,hl,hp] with X hx hL hpow
  let L := Real.log (X:ℝ)
  have hx0 : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  change A * (1 / Real.log 2 + 1) ≤ L at hL
  change L ^ (3 : ℝ) ≤ (X:ℝ) ^ (1/4:ℝ) at hpow
  norm_num at hpow
  have h1 : 1 ≤ L := (one_le_mul_of_one_le_of_one_le ha (by
    linarith only [one_div_pos.mpr h2])).trans hL
  have hl0 := zero_lt_one.trans_le h1
  have hsq : (0:ℝ) < X.sqrt := by
    exact_mod_cast (Nat.sqrt_pos.mpr (by omega : 0 < X))
  have hb : ((idealBall K X.sqrt).card:ℝ) ≤ A * Real.sqrt (X:ℝ) := by
    have ht : ((idealBall K X.sqrt).card:ℝ) / X.sqrt ≤ C := hc (Set.mem_range_self _)
    have hs : (X.sqrt:ℝ) ≤ Real.sqrt (X:ℝ) := by
      rw [Real.le_sqrt (by positivity) hx0.le, sq]
      exact_mod_cast Nat.sqrt_le X
    exact ((div_le_iff₀ hsq).mp (ht.trans (le_max_right _ _))).trans
      (mul_le_mul_of_nonneg_left hs ha0.le)
  have hm : (Nat.log 2 X:ℝ) + 1 ≤ (1 / Real.log 2 + 1) * L := by
    have ht := Real.log_le_log (by positivity : (0:ℝ) < 2 ^ Nat.log 2 X)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0) : (2:ℝ)^Nat.log 2 X ≤ X)
    rw [Real.log_pow] at ht
    have ht' : (Nat.log 2 X:ℝ) ≤ L / Real.log 2 := (le_div_iff₀ h2).mpr ht
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add ht' h1
  calc
    _ ≤ A * Real.sqrt (X:ℝ) * ((1 / Real.log 2 + 1) * L) * L := by
      unfold powerMass; exact mul_le_mul_of_nonneg_right
        (mul_le_mul hb hm (by positivity) (by positivity)) hl0.le
    _ = Real.sqrt (X:ℝ) * (A * (1 / Real.log 2 + 1)) * L ^ 2 := by ring
    _ ≤ Real.sqrt (X:ℝ) * L * L ^ 2 := by gcongr
    _ = Real.sqrt (X:ℝ) * L ^ 3 := by ring
    _ ≤ Real.sqrt (X:ℝ) * (X:ℝ) ^ (1/4:ℝ) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [Real.sqrt_eq_rpow,← Real.rpow_add hx0]; norm_num

private lemma powerMass_scaled (hpow : powerMass K X ≤ (X:ℝ) ^ (3/4:ℝ))
    {B : ℝ} {n : ℕ} (hB : 5 ≤ B) (hb : (n:ℝ) ≤ B) (hx : 2 ≤ X)
    (hL : B^55 ≤ Real.log (X:ℝ)) : powerMass K X ≤ X / B^n := by
  have h1 : 1 ≤ B := by linarith only [hB]
  have h0 := zero_lt_one.trans_le h1
  have hx0 : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hn : B ^ n ≤ (X:ℝ) ^ (1/4:ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_rpow hx0]
    have ht := mul_le_mul hb (show Real.log B ≤ B by
      linarith only [Real.log_le_sub_one_of_pos h0]) (Real.log_nonneg h1) h0.le
    have hu : 4 * B ^ 2 ≤ B^55 := by
      refine (mul_le_mul_of_nonneg_right (by linarith only [hB] : 4 ≤ B)
        (sq_nonneg B)).trans ?_
      rw [← pow_succ']; exact pow_le_pow_right₀ h1 (by decide)
    linarith only [ht,hu,hL]
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul hpow hn (by positivity) (by positivity)).trans_eq
    (by rw [← Real.rpow_add hx0,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one])

variable [IsPrincipalIdealRing (𝓞 K)] {d e : 𝓞 K}

theorem rayPrimes_coprime (hd : d ≠ 0) (hy : nrm d ≤ Y)
    {I : Ideal (𝓞 K)} (hi : I ∈ rayPrimes K Y X) : IsCoprime (gen I) d := by
  have hp := (Finset.mem_filter.mp hi).2
  have hgen : Prime (gen I) := by
    have hg : spanI (gen I) ≠ 0 := by rw [spanI_gen]; exact hp.1.ne_zero
    apply (Ideal.span_singleton_prime (gen_ne_zero hp.1.ne_zero)).mp
    apply (Ideal.prime_iff_isPrime hg).mp
    rw [spanI_gen]; exact hp.1
  apply hgen.coprime_iff_not_dvd.mpr
  intro h
  have hn := nrm_le_of_dvd hd h
  rw [← absNorm_spanI,spanI_gen] at hn
  exact hp.2.not_ge (hn.trans hy)

private lemma ray_vm_eventually (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, |(∑ I ∈ idealBall K X, vm I) - (X:ℝ)| ≤ ε * X ∧
      powerMass K X ≤ ε * X := by
  obtain ⟨C,hC,hp⟩ := cyclo_prime_ideal_theorem K p 1 zero_lt_one
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (C/ε))
  have ht := (tendsto_rpow_atTop (by norm_num : 0 < (1/4:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2,powerMass_eventually K,hl,
    ht.eventually (eventually_ge_atTop (1/ε))] with X hX hpow hL hq
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans hx
  constructor
  · refine (hp X hX).trans ?_
    rw [Real.rpow_one, ← div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (Real.log_pos hx)).mpr ?_) hx0.le
    rw [mul_comm]; exact (div_le_iff₀ he).mp hL
  · change 1 / ε ≤ (X:ℝ) ^ (1/4:ℝ) at hq
    have hu : 1 ≤ ε * (X:ℝ) ^ (1/4:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ he).mp hq
    refine hpow.trans ((le_mul_of_one_le_left (by positivity) hu).trans_eq ?_)
    rw [mul_assoc,← Real.rpow_add hx0,show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one]

theorem rayPrincipal_eventually (K : Type) [Field K] [NumberField K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]
    {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {Y X : ℕ}, N ≤ Y → 2 * Y ≤ X → ∀ {d : 𝓞 K}, d ≠ 0 → nrm d ≤ Y →
      (1 - ε) * ((X:ℝ) - Y) ≤
        (∑ I ∈ rayPrimes K Y X, (vm I:ℂ) * qCharEval (1 : QChar d) (gen I)).re := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ray_vm_eventually K p (show 0 < ε/6 by positivity))
  refine ⟨N, ?_⟩
  intro Y X hY hX d hd hy
  have hle : Y ≤ X := by omega
  have hx := hN X (hY.trans hle)
  have ha := hN Y hY
  have hr := rayPrimes_power_error hle (fun _ : Ideal (𝓞 K) => 1) (fun _ => norm_one.le)
  simp only [mul_one, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hr
  have hs : (∑ I ∈ rayPrimes K Y X, (vm I:ℂ) * qCharEval (1 : QChar d) (gen I)) =
      ((∑ I ∈ rayPrimes K Y X, vm I : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun I hi => by
      rw [qCharEval_one_apply, ite_eq_left (rayPrimes_coprime hd hy hi),mul_one])
  rw [hs,Complex.ofReal_re]
  have hxy : 2 * (Y:ℝ) ≤ X := by exact_mod_cast hX
  have hxy' := mul_le_mul_of_nonneg_left hxy he.le
  linarith only [(abs_le.mp hx.1).1,(abs_le.mp ha.1).2,(abs_le.mp hr).2,hx.2,
    hxy',mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) Y)]

variable {B C δ : ℝ} {k n : ℕ}

theorem PrimeScale.ray_primes (h : PrimeScale K δ B)
    (hC : 1 ≤ C) (hl : LatticeBound K δ C k) (hbase : C + dedekindZeta_residue K ≤ B)
    (hd : d ≠ 0)
    (hn : (C + dedekindZeta_residue K) * (nrm d : ℝ)^k * 5 ≤ Real.exp (B/2 * δ))
    {χ : QChar d} (hχ : χ ≠ 1) (hu : ∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) = 1)
    (hx : ¬Exceptional B χ)
    (hord : 48 ≤ n) (hb : 200 * (n:ℝ) ≤ B * δ) (hY : 2 ≤ Y) (hYX : Y ≤ X)
    (hL : B ^ 55 ≤ Real.log (Y : ℝ)) (hm : powerMass K X ≤ (X:ℝ)^(3/4:ℝ)) :
    ‖∑ I ∈ rayPrimes K Y X, (vm I : ℂ) * qCharEval χ (gen I)‖ ≤
      (11 + 8 * (deg K : ℝ) * Real.log (X : ℝ)) * X / B^n := by
  have hB : 0 < B := by linarith only [h.weak.large]
  have hnb : (n:ℝ) ≤ B := by
    linarith only [hb,mul_le_mul_of_nonneg_left h.weak.half hB.le,Nat.cast_nonneg (α := ℝ) n]
  have hxy : (Y:ℝ) ≤ X := by exact_mod_cast hYX
  have hy0 : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlog := Real.log_le_log hy0 hxy
  have hp := powerMass_scaled hm h.weak.large hnb (hY.trans hYX) (hL.trans hlog)
  have hsY := h.ray_psi hC hl hbase hd hn hχ hu hx hord hb hY hL
  have hsX := h.ray_psi hC hl hbase hd hn hχ hu hx hord hb (hY.trans hYX) (hL.trans hlog)
  have hly := Real.log_natCast_nonneg Y
  have hlx := Real.log_natCast_nonneg X
  have hsY' := hsY.trans (show (5 + 4 * (deg K : ℝ) * Real.log (Y : ℝ)) * Y / B^n ≤
      (5 + 4 * (deg K : ℝ) * Real.log (X : ℝ)) * X / B^n by gcongr)
  have hdiff := rayPrimes_power_error hYX (fun I => qCharEval χ (gen I))
    (fun I => norm_qCharEval_le_one hd _ _)
  rw [norm_sub_rev] at hdiff
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add (hdiff.trans hp) ((norm_sub_le _ _).trans
      (add_le_add hsX hsY'))).trans_eq (by ring))

theorem fixed_rays_eventually [IsTotallyComplex K] (p : ℕ) [Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ K] (hd : d ≠ 0) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hC : 1 ≤ C) (hl : LatticeBound K δ C k) :
    ∀ᶠ B : ℝ in atTop, ∀ χ : QChar d, ¬Exceptional B χ := by
  let _ := fintypeQChar hd
  refine eventually_all.mpr (fun χ => ?_)
  by_cases hh : ∃ V : ℝ, Exceptional V χ
  · obtain ⟨_,hχ,hχ₂,ξ,heval,_⟩ := hh
    have hξ := (realIdeal_of_quadratic hχ₂ heval).norm_le
    have hg : GoodMode (fun _ : Arch K => (1 : ℂ)) 1 := {
      one_le := le_rfl
      norm := fun _ _ => norm_one
      mul := fun _ _ => (one_mul _).symm
      scale := fun _ _ _ _ => rfl
      lip := by intro x y r hr _ _; rw [sub_self,norm_zero]; positivity }
    have hb := hl.2 hd hg (Or.inl hχ) ξ hξ (fun x hx => by rw [heval x hx,mul_one])
    rw [mul_one] at hb
    have hm : (1 : ℝ) ≤ nrm d := by
      exact_mod_cast Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd)
    have hD := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (n := k) hm)
    have hc : ContinuousAt (qLFunction ξ) 1 :=
      (qLFunction_differentiableAt hδ hδ' hD hb
        (by rw [Complex.one_re]; linarith only [hδ])).continuousAt
    have hn := norm_pos_iff.mpr (qLFunction_ne_zero_at_one_of_quadratic
      K p hd hχ hχ₂ hξ heval hc)
    filter_upwards [eventually_ge_atTop (1:ℝ),
      eventually_gt_atTop (1 / ‖qLFunction ξ 1‖)] with B hB hu
    rintro ⟨_,_,ψ,he,hψ⟩
    have heq : ψ = ξ := by
      ext I
      by_cases hi : I = 0
      · rw [hi,map_zero,map_zero]
      rw [← spanI_gen I,he _ (gen_ne_zero hi),heval _ (gen_ne_zero hi)]
    rw [heq] at hψ
    have hu' : 1 / ‖qLFunction ξ 1‖ < B^8 := hu.trans_le (le_self_pow₀ hB (by decide))
    rw [div_lt_iff₀ hn] at hu'
    have hB0 := zero_lt_one.trans_le hB
    rw [le_div_iff₀ (by positivity),mul_comm] at hψ
    exact hu'.not_ge hψ
  · exact Eventually.of_forall fun B h => hh ⟨B,h⟩

/-- A ray induced from a fixed modulus has the full large-modulus
    saving, including if the lifted character itself was exceptional. -/
theorem PrimeScale.ray_primes_lift (h : PrimeScale K δ B)
    (hC : 1 ≤ C) (hl : LatticeBound K δ C k) (hbase : C + dedekindZeta_residue K ≤ B)
    (hd : d ≠ 0) (hdy : nrm d ≤ Y)
    (hn : (C + dedekindZeta_residue K) * (nrm d : ℝ)^k * 5 ≤ Real.exp (B/2 * δ))
    {χ : QChar d} (hχ : χ ≠ 1) (hu : ∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) = 1)
    (hfix : ∀ ψ : QChar e, ¬Exceptional B ψ)
    (hx : Exceptional B χ → qFactorsThrough χ e)
    (hord : 48 ≤ n) (hb : 200 * (n:ℝ) ≤ B * δ) (hY : 2 ≤ Y) (hYX : Y ≤ X)
    (hL : B ^ 55 ≤ Real.log (Y : ℝ)) (hm : powerMass K X ≤ (X:ℝ)^(3/4:ℝ)) :
    ‖∑ I ∈ rayPrimes K Y X, (vm I : ℂ) * qCharEval χ (gen I)‖ ≤
      (11 + 8 * (deg K : ℝ) * Real.log (X : ℝ)) * X / B^n := by
  by_cases hbad : Exceptional B χ
  · obtain ⟨he,ψ,hψ⟩ := hx hbad
    have hed : e ≠ 0 := by intro hz; rw [hz,zero_dvd_iff] at he; exact hd he
    have hψ1 : ψ ≠ 1 := by
      intro h1; exact hχ (by rw [hψ,h1,qChangeLevel_one])
    have hψu : ∀ u : (𝓞 K)ˣ, qCharEval ψ (u : 𝓞 K) = 1 := by
      intro u
      rw [← qChangeLevel_eval_of_isCoprime he ψ (qIsCoprime_unit d u),← hψ]
      exact hu u
    have hs : (∑ I ∈ rayPrimes K Y X, (vm I:ℂ) * qCharEval χ (gen I)) =
        ∑ I ∈ rayPrimes K Y X, (vm I:ℂ) * qCharEval ψ (gen I) := by
      refine Finset.sum_congr rfl fun I hi => ?_
      rw [hψ,qChangeLevel_eval_of_isCoprime he ψ (rayPrimes_coprime hd hdy hi)]
    rw [hs]
    refine h.ray_primes hC hl hbase hed (le_trans ?_ hn) hψ1 hψu
      (hfix ψ) hord hb hY hYX hL hm
    have hCp := zero_lt_one.trans_le hC
    have hr := dedekindZeta_residue_pos K
    gcongr
    exact nrm_le_of_dvd hd he
  · exact h.ray_primes hC hl hbase hd hn hχ hu hbad hord hb hY hYX hL hm

omit [IsPrincipalIdealRing (𝓞 K)] [NumberField K] in
private lemma split_kernel {χ : QChar d} {a b x : 𝓞 K}
    (hd : d = e * (a * b)) (hc : IsCoprime a b)
    (hx : IsCoprime x d) (he : e ∣ x - 1) (hu : qCharEval χ x ≠ 1) :
    (∃ z, IsCoprime z d ∧ e * b ∣ z - 1 ∧ qCharEval χ z ≠ 1) ∨
    (∃ z, IsCoprime z d ∧ e * a ∣ z - 1 ∧ qCharEval χ z ≠ 1) := by
  obtain ⟨t,ht⟩ := he
  obtain ⟨u,v,hv⟩ := hc
  let y := 1 + e * b * (v*t)
  let z := 1 + e * a * (u*t)
  have hprod : qCharEval χ y * qCharEval χ z = qCharEval χ x := by
    rw [← qCharEval_mul, qCharEval, qCharEval]
    apply congrArg χ
    apply qModMk_eq_iff.mpr
    refine ⟨e*t^2*u*v,?_⟩
    dsimp [y,z]
    rw [hd]
    linear_combination -ht + e*t*hv
  have hn := (qCharEval_ne_zero_iff χ x).mpr hx
  have hne : qCharEval χ y * qCharEval χ z ≠ 0 := hprod.symm ▸ hn
  by_cases hy : qCharEval χ y = 1
  · right
    rw [hy, one_mul] at hprod
    refine ⟨z, (qCharEval_ne_zero_iff χ z).mp (right_ne_zero_of_mul hne),
      ⟨u*t,by dsimp [z]; ring⟩,?_⟩
    exact hprod.symm ▸ hu
  · left
    exact ⟨y,(qCharEval_ne_zero_iff χ y).mp (left_ne_zero_of_mul hne),
      ⟨v*t,by dsimp [y]; ring⟩,hy⟩

omit [IsPrincipalIdealRing (𝓞 K)] [NumberField K] in
private lemma isolate_kernel {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → 𝓞 K)
    (hc : (s:Set ι).Pairwise (fun i j => IsCoprime (f i) (f j)))
    {χ : QChar d} {x : 𝓞 K} (hd : d = e * ∏ i ∈ s, f i)
    (hx : IsCoprime x d) (he : e ∣ x - 1) (hu : qCharEval χ x ≠ 1) :
    ∃ i ∈ s, ∃ y, IsCoprime y d ∧ e * (∏ j ∈ s.erase i, f j) ∣ y - 1 ∧
      qCharEval χ y ≠ 1 := by
  induction s using Finset.induction_on generalizing e x with
  | empty =>
    simp only [Finset.prod_empty,mul_one] at hd
    have hv : d ∣ x - 1 := hd.symm ▸ he
    exact (hu (by rw [qCharEval, qModMk_eq_iff.mpr hv,map_one,map_one])).elim
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at hd
    have hp : IsCoprime (f i) (∏ j ∈ s, f j) := by
      refine IsCoprime.prod_right fun j hj => hc (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hj) (fun hij => hi (hij.symm ▸ hj))
    rcases split_kernel hd hp hx he hu with ⟨z,hz,hze,hzu⟩ | ⟨z,hz,hze,hzu⟩
    · exact ⟨i,Finset.mem_insert_self _ _,z,hz,by rw [Finset.erase_insert hi]; exact hze,hzu⟩
    · have hs : (s : Set ι).Pairwise (fun i j => IsCoprime (f i) (f j)) :=
        fun _ h1 _ h2 hne => hc (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2) hne
      obtain ⟨j,hj,y,hy,hye,hyu⟩ := ih hs (by rw [hd,mul_assoc]) hz hze hzu
      refine ⟨j,Finset.mem_insert_of_mem hj,y,hy,?_,hyu⟩
      have hij : i ≠ j := fun hij => hi (hij.symm ▸ hj)
      rw [Finset.erase_insert_of_ne hij, Finset.prod_insert
        (show i ∉ s.erase j from fun h => hi (Finset.mem_of_mem_erase h)),← mul_assoc]
      exact hye

omit [IsPrincipalIdealRing (𝓞 K)] in
/-- Given any fixed protected factor e, keep all the remaining mutually
    coprime factors except possibly one. Every exceptional character that
    fails to descend to e is then detected by a stabilizing unit. -/
theorem ray_select {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → 𝓞 K)
    (hc : (s:Set ι).Pairwise (fun i j => IsCoprime (f i) (f j)))
    (hd : d ≠ 0) (hf : d = e * ∏ i ∈ s, f i)
    (hsub : Set.Subsingleton {χ : QChar d | Exceptional B χ}) :
    ∃ t : Finset ι, t ⊆ s ∧ s.card ≤ t.card + 1 ∧
      ∀ χ : QChar d, Exceptional B χ → ¬qFactorsThrough χ e →
        ∃ y, IsCoprime y d ∧ e * (∏ j ∈ t, f j) ∣ y - 1 ∧ qCharEval χ y ≠ 1 := by
  by_cases hh : ∃ χ : QChar d, Exceptional B χ ∧ ¬qFactorsThrough χ e
  · obtain ⟨χ,hχ,hn⟩ := hh
    have he : e ∣ d := ⟨_,hf⟩
    rw [qFactorsThrough_iff_ker hd he] at hn
    push Not at hn
    obtain ⟨u,hu,hv⟩ := hn
    obtain ⟨x,hx⟩ := qModMk_surjective d (u:QMod d)
    have hxe : e ∣ x - 1 := by
      have hum : qModMap he (u:QMod d) = 1 := by
        have := congrArg Units.val hu
        simpa using this
      rw [← hx, qModMap_mk] at hum
      exact qModMk_eq_iff.mp (by rw [hum,map_one])
    have hx' : IsCoprime x d := isUnit_qModMk_iff.mp (hx.symm ▸ u.isUnit)
    obtain ⟨i,hi,y,hy,he',hny⟩ := isolate_kernel s f hc hf hx' hxe
      (χ := χ) (by rw [qCharEval,hx]; exact hv)
    refine ⟨s.erase i, Finset.erase_subset _ _, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hi]; omega
    intro ψ hψ _
    have heq : ψ = χ := hsub hψ hχ
    exact heq.symm ▸ (show ∃ y, IsCoprime y d ∧ e * (∏ j ∈ s.erase i, f j) ∣ y - 1 ∧
      qCharEval χ y ≠ 1 from ⟨y,hy,he',hny⟩)
  · exact ⟨s,Finset.Subset.refl _,by omega,fun χ hχ hn => (hh ⟨χ,hχ,hn⟩).elim⟩

end Seven
end
end

section
open NumberField CMGold Filter
open scoped Classical
noncomputable section
namespace Seven

variable {K : Type} [Field K] [NumberField K]
variable {X Y : ℕ} {C δ ε r : ℝ} {k : ℕ} {d e : 𝓞 K}

private lemma ray_modulus_small (hδ : 0 < δ) (hC : 1 ≤ C) (hr : 1 ≤ r)
    (hbig : 2 * (5 * (C + dedekindZeta_residue K) + k) / δ ≤ r)
    (hd : (nrm d:ℝ) ≤ Real.exp r) :
    (C + dedekindZeta_residue K) * (nrm d : ℝ)^k * 5 ≤ Real.exp (r^2/2 * δ) := by
  let A := 5 * (C + dedekindZeta_residue K)
  have hA : 0 ≤ A := by dsimp [A]; linarith only [hC,dedekindZeta_residue_pos K]
  have hh : A ≤ Real.exp (A*r) :=
    (le_mul_of_one_le_right hA hr).trans
      (by linarith only [Real.add_one_le_exp (A*r)])
  calc
    _ = A * (nrm d:ℝ)^k := by dsimp [A]; ring
    _ ≤ Real.exp (A*r) * (Real.exp r)^k := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
      have hs : 2 * (A + k) ≤ r * δ := (div_le_iff₀ hδ).mp hbig
      linarith only [mul_le_mul_of_nonneg_right hs (zero_le_one.trans hr)]

private lemma ray_unscaled_cost (hr : 62 ≤ r)
    (hdeg : 2 * (11 + 16 * (deg K:ℝ)) ≤ ε * r^2)
    (hd : (nrm d:ℝ) ≤ Real.exp r) (hd0 : d ≠ 0)
    (hl : Real.log (X:ℝ) ≤ 2 * (r^2)^60) (hxy : 2 * Y ≤ X) :
    (qTotient d:ℝ) * ((11 + 8 * (deg K:ℝ) * Real.log (X:ℝ)) * X /
      (r^2)^(⌈r⌉₊ + 61)) ≤ ε * ((X:ℝ) - Y) := by
  let B := r^2
  have h1 : 1 ≤ B := by dsimp [B]; nlinarith only [hr]
  have hB := zero_lt_one.trans_le h1
  have hh : (qTotient d:ℝ) ≤ B^⌈r⌉₊ := by
    refine (Nat.cast_le.mpr (qTotient_le_nrm hd0)).trans (hd.trans ?_)
    calc
      _ ≤ Real.exp (⌈r⌉₊ : ℝ) := Real.exp_le_exp.mpr (Nat.le_ceil _)
      _ = Real.exp 1 ^ ⌈r⌉₊ := by rw [← Real.exp_nat_mul,mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le
        (by dsimp [B]; nlinarith only [hr,Real.exp_one_lt_three]) _
  have hX : (X:ℝ) ≤ 2 * ((X:ℝ) - Y) := by
    have : 2 * (Y:ℝ) ≤ X := by exact_mod_cast hxy
    linarith only [this]
  have hcost : 11 + 8 * (deg K:ℝ) * Real.log (X:ℝ) ≤
      (11 + 16 * (deg K:ℝ)) * B^60 := by
    change Real.log (X:ℝ) ≤ 2 * B^60 at hl
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (deg K)),
      one_le_pow₀ (n:=60) h1]
  have hL := Real.log_natCast_nonneg X
  have hy : 0 ≤ (X:ℝ) - Y := by linarith only [hX,Nat.cast_nonneg (α:=ℝ) X]
  have hdeg' : 2 * (11 + 16 * (deg K:ℝ)) ≤ ε * B := hdeg
  change (qTotient d:ℝ) * ((11 + 8 * (deg K:ℝ) * Real.log (X:ℝ)) * X /
      B^(⌈r⌉₊ + 61)) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ B^⌈r⌉₊ * ((11 + 16 * (deg K:ℝ)) * B^60 * (2 * ((X:ℝ) - Y))) := by gcongr
    _ = (2 * (11 + 16 * (deg K:ℝ))) * (B^⌈r⌉₊ * B^60 * ((X:ℝ) - Y)) := by ring
    _ ≤ (ε * B) * (B^⌈r⌉₊ * B^60 * ((X:ℝ) - Y)) :=
      mul_le_mul_of_nonneg_right hdeg' (by positivity)
    _ = _ := by rw [pow_add,pow_succ B 60]; ring

variable [IsPrincipalIdealRing (𝓞 K)]

structure RayWindow (d e : 𝓞 K) (ε : ℝ) (Y X : ℕ) : Prop where
  principal : (1 - ε) * ((X:ℝ) - Y) ≤
    (∑ I ∈ rayPrimes K Y X, (vm I:ℂ) * qCharEval (1 : QChar d) (gen I)).re
  other : ∃ B : ℝ, Set.Subsingleton {χ : QChar d | Exceptional B χ} ∧
    ∀ χ : QChar d, χ ≠ 1 → (∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) = 1) →
      (Exceptional B χ → qFactorsThrough χ e) →
      (qTotient d:ℝ) * ‖∑ I ∈ rayPrimes K Y X, (vm I : ℂ) * qCharEval χ (gen I)‖ ≤
        ε * ((X:ℝ) - Y)

theorem rayWindow_eventually [IsTotallyComplex K] (p : ℕ) [Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ K] (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hC : 1 ≤ C) (hl : LatticeBound K δ C k) (he : 0 < ε) (he0 : e ≠ 0) :
    ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, 2 * Y ≤ X → X ≤ 3 * Y → ∀ d : 𝓞 K, d ≠ 0 →
      (nrm d:ℝ) ≤ Real.exp ((Real.log (Y:ℝ)) ^ (1/120:ℝ)) → RayWindow d e ε Y X := by
  let R : ℕ → ℝ := fun Y => (Real.log (Y:ℝ)) ^ (1/120:ℝ)
  have hR : Tendsto R atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/120:ℝ))).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hs : Tendsto (fun Y => R Y ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hR
  obtain ⟨N,hN⟩ := rayPrincipal_eventually K p he
  obtain ⟨M,hM⟩ := eventually_atTop.mp (powerMass_eventually K)
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop N, eventually_ge_atTop M,
    hR.eventually (eventually_ge_atTop 62), hR.eventually (eventually_ge_atTop (400/δ)),
    hR.eventually (eventually_ge_atTop (2*(5*(C + dedekindZeta_residue K) + k)/δ)),
    hs.eventually (primeScale_eventually K hδ hδ'),
    hs.eventually (eventually_ge_atTop (C + dedekindZeta_residue K)),
    hs.eventually (eventually_ge_atTop (2 * (11 + 16 * (deg K:ℝ))/ε)),
    hs.eventually (fixed_rays_eventually p he0 hδ hδ' hC hl)]
    with Y hY hNy hMy hr h400 hbig hscale hbase hdeg hfix
  intro X hX hX' d hd hn
  let r := R Y
  let n := ⌈r⌉₊ + 61
  have hr0 : 0 < r := by linarith only [show 62 ≤ r from hr]
  have h1 : 1 ≤ r := by linarith only [show 62 ≤ r from hr]
  have h1' := one_le_pow₀ (n:=2) h1
  have hxy : Y ≤ X := by omega
  have hy : (3:ℝ) ≤ Y := by exact_mod_cast hY
  have hy0 : 0 < (Y:ℝ) := by linarith only [hy]
  have hlg : (r^2)^60 = Real.log (Y:ℝ) := by
    dsimp [r,R]
    rw [← pow_mul,← Real.rpow_mul_natCast (Real.log_natCast_nonneg Y),
      show (1/120:ℝ) * ((2*60:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  have hdy : nrm d ≤ Y := by
    have hh : r ≤ Real.log (Y:ℝ) := by
      rw [← hlg,← pow_mul]; exact le_self_pow₀ h1 (by decide)
    have ht : (nrm d:ℝ) ≤ Y := hn.trans
      ((Real.exp_le_exp.mpr hh).trans_eq (Real.exp_log hy0))
    exact_mod_cast ht
  have hlog : Real.log (X:ℝ) ≤ 2 * (r^2)^60 := by
    rw [hlg]
    have h3 : (X:ℝ) ≤ 3 * Y := by exact_mod_cast hX'
    have hx : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
    have ht := Real.log_le_log hx (by nlinarith only [h3,hy] : (X:ℝ) ≤ (Y:ℝ)^2)
    simpa only [Real.log_pow,Nat.cast_ofNat] using ht
  have hbn : 200 * (n:ℝ) ≤ r^2 * δ := by
    have hr' : 400 ≤ r * δ := (div_le_iff₀ hδ).mp h400
    have hn' : (n:ℝ) ≤ 2*r := by
      dsimp [n]; push_cast
      linarith only [Nat.ceil_lt_add_one hr0.le,show 62 ≤ r from hr]
    linarith only [hn',mul_le_mul_of_nonneg_left hr' hr0.le]
  have hm := ray_modulus_small hδ hC h1 hbig hn
  refine ⟨hN hNy hX hd hdy, r^2, hscale.exceptions hC hl hd hm, ?_⟩
  intro χ hχ hu hbad
  have hx := hscale.ray_primes_lift hC hl hbase hd hdy hm hχ hu hfix hbad
    (by dsimp [n]; omega : 48 ≤ n) hbn (by omega : 2 ≤ Y) hxy
    ((pow_le_pow_right₀ h1' (by decide : 55 ≤ 60)).trans_eq hlg) (hM X (hMy.trans hxy))
  refine (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
    (ray_unscaled_cost hr ?_ hn hd hlog hX)
  rw [mul_comm ε]; exact (div_le_iff₀ he).mp hdeg

end Seven
end
end
end

