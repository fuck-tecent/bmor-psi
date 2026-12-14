import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.FiniteChars
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.ModePNT
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Units
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Arithmetic
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.SiegelLattice
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Siegel1

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Siegel2 (Apache-2.0). -/

/- Adapted from zc635, QGold5Siegel2, Apache-2.0.
Quadratic characters are evaluated on ideals and the analytic radius depends on the field. -/
open NumberField Complex Real MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace CMGold

/-- A nonprincipal finite real character which descends to principal ideals. -/
structure RealRay (K : Type) [Field K] [NumberField K] where
  d : 𝓞 K
  hd : d ≠ 0
  χ : QChar d
  nonprincipal : χ ≠ 1
  quadratic : χ ^ 2 = 1
  units : ∀ u : (𝓞 K)ˣ, qCharEval χ u = 1

namespace RealRay

variable {K : Type} [Field K] [NumberField K]

def size (r : RealRay K) : ℝ := nrm r.d

lemma one_le_size (r : RealRay K) : 1 ≤ r.size := by
  have h : 1 ≤ nrm r.d := Nat.pos_of_ne_zero (mt nrm_eq_zero.mp r.hd)
  unfold size
  exact_mod_cast h

lemma size_pos (r : RealRay K) : 0 < r.size := lt_of_lt_of_le zero_lt_one r.one_le_size

variable [IsPrincipalIdealRing (𝓞 K)]

def Primitive (r : RealRay K) : Prop := qStandard r.d ∧ qIsPrimitive r.χ

omit [IsPrincipalIdealRing (𝓞 K)] in
lemma eval_associated (r : RealRay K) {z w : 𝓞 K} (h : Associated z w) :
    qCharEval r.χ z = qCharEval r.χ w := by
  obtain ⟨u, rfl⟩ := h
  rw [qCharEval_mul, r.units, mul_one]

/-- The ideal character induced by a finite character trivial on units. -/
def ξ (r : RealRay K) : Ideal (𝓞 K) →*₀ ℂ where
  toFun I := if I = 0 then 0 else qCharEval r.χ (gen I)
  map_zero' := by simp
  map_one' := by
    rw [ite_eq_right one_ne_zero]
    have ha : Associated (gen (1 : Ideal (𝓞 K))) 1 := by
      apply Ideal.span_singleton_eq_span_singleton.mp
      change spanI (gen (1 : Ideal (𝓞 K))) = Ideal.span {(1 : 𝓞 K)}
      rw [spanI_gen]
      simp
    rw [r.eval_associated ha, qCharEval_one]
  map_mul' I J := by
    by_cases hi : I = 0
    · simp [hi]
    by_cases hj : J = 0
    · simp [hj]
    rw [ite_eq_right (mul_ne_zero hi hj), ite_eq_right hi, ite_eq_right hj]
    have ha : Associated (gen (I * J)) (gen I * gen J) := by
      apply Ideal.span_singleton_eq_span_singleton.mp
      change spanI (gen (I * J)) = spanI (gen I * gen J)
      rw [spanI_gen, spanI_mul, spanI_gen, spanI_gen]
    rw [r.eval_associated ha, qCharEval_mul]

lemma eval (r : RealRay K) (z : 𝓞 K) (hz : z ≠ 0) : r.ξ (spanI z) = qCharEval r.χ z := by
  change (if spanI z = 0 then 0 else _) = _
  rw [ite_eq_right (mt spanI_eq_zero.mp hz), r.eval_associated (gen_span z)]

lemma norm_le_one (r : RealRay K) (I : Ideal (𝓞 K)) : ‖r.ξ I‖ ≤ 1 := by
  by_cases hI : I = 0
  · rw [hI, map_zero]; simp only [norm_zero, zero_le_one]
  rw [← spanI_gen I, r.eval _ (gen_ne_zero hI)]
  exact norm_qCharEval_le_one r.hd r.χ _

lemma values (r : RealRay K) (I : Ideal (𝓞 K)) :
    r.ξ I = 0 ∨ r.ξ I = 1 ∨ r.ξ I = -1 := by
  by_cases hI : I = 0
  · exact Or.inl (by rw [hI,map_zero])
  rw [← spanI_gen I, r.eval _ (gen_ne_zero hI)]
  exact MulChar.isQuadratic_iff_sq_eq_one.mpr r.quadratic (qModMk r.d (gen I))

lemma dirBound (r : RealRay K) {δ C : ℝ} {M : ℕ} (hray : RayBound K δ C M) :
    DirBound r.ξ δ (C * r.size ^ M) :=
  hray r.hd r.χ r.nonprincipal r.quadratic r.ξ r.eval

omit [IsPrincipalIdealRing (𝓞 K)] in
lemma size_pow (r : RealRay K) {C : ℝ} {M : ℕ} (hC : 1 ≤ C) : 1 ≤ C * r.size ^ M :=
  one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ r.one_le_size)

omit [NumberField K] [IsPrincipalIdealRing (𝓞 K)] in
private lemma eval_prod {d e : 𝓞 K} (χ : QChar d) (ψ : QChar e) (z : 𝓞 K) :
    qCharEval (qChangeLevel (dvd_mul_right d e) χ * qChangeLevel (dvd_mul_left e d) ψ) z =
      qCharEval χ z * qCharEval ψ z := by
  by_cases hcop : IsCoprime z (d * e)
  · change (_ * _ : QChar (d * e)) (qModMk _ z) = _
    rw [MulChar.mul_apply]
    change qCharEval (qChangeLevel (dvd_mul_right d e) χ) z *
      qCharEval (qChangeLevel (dvd_mul_left e d) ψ) z = _
    rw [qChangeLevel_eval_of_isCoprime _ _ hcop, qChangeLevel_eval_of_isCoprime _ _ hcop]
  · rw [qCharEval_eq_zero_of_not_isCoprime _ hcop]
    by_cases hd : IsCoprime z d
    · have he : ¬ IsCoprime z e := fun he => hcop (hd.mul_right he)
      rw [qCharEval_eq_zero_of_not_isCoprime ψ he, mul_zero]
    · rw [qCharEval_eq_zero_of_not_isCoprime χ hd, zero_mul]

omit [NumberField K] [IsPrincipalIdealRing (𝓞 K)] in
private lemma lift_sq {d e : 𝓞 K} (h : d ∣ e) {χ : QChar d} (hsq : χ ^ 2 = 1) :
    qChangeLevel h χ ^ 2 = 1 := by
  rw [sq, ← qChangeLevel_mul, ← sq, hsq, qChangeLevel_one]

def prod {r s : RealRay K} (hr : r.Primitive) (hs : s.Primitive)
    (h : r.size < s.size) : RealRay K where
  d := r.d * s.d
  hd := mul_ne_zero r.hd s.hd
  χ := qChangeLevel (dvd_mul_right r.d s.d) r.χ * qChangeLevel (dvd_mul_left s.d r.d) s.χ
  nonprincipal := qProdChar_ne_one hr.2 hs.2 (by
    intro ha
    have he := hr.1.eq_of_associated hs.1 ha
    exact h.ne (by rw [size, size, he]))
  quadratic := by
    rw [mul_pow, lift_sq _ r.quadratic, lift_sq _ s.quadratic, one_mul]
  units u := by rw [eval_prod, r.units, s.units, one_mul]

lemma size_prod {r s : RealRay K} (hr : r.Primitive) (hs : s.Primitive)
    (h : r.size < s.size) : (prod hr hs h).size = r.size * s.size := by
  change (nrm (r.d * s.d) : ℝ) = _
  rw [nrm_mul, Nat.cast_mul]
  rfl

lemma eval_prod_ideal {r s : RealRay K} (hr : r.Primitive) (hs : s.Primitive)
    (h : r.size < s.size) (I : Ideal (𝓞 K)) :
    (prod hr hs h).ξ I = r.ξ I * s.ξ I := by
  by_cases hI : I = 0
  · rw [hI, map_zero, map_zero, zero_mul]
  rw [← spanI_gen I, eval _ _ (gen_ne_zero hI), eval _ _ (gen_ne_zero hI),
    eval _ _ (gen_ne_zero hI)]
  exact eval_prod r.χ s.χ _

lemma finite_primitive (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
    (N : ℕ) : {r : RealRay K | r.Primitive ∧ nrm r.d ≤ N}.Finite := by
  let S := {d : 𝓞 K | qStandard d ∧ nrm d ≤ N}
  let _ : Fintype S := (qStandard_finite K N).fintype
  let _ : ∀ d : S, Fintype (QChar d.1) := fun d => fintypeQChar d.2.1.1
  let f : {r : RealRay K | r.Primitive ∧ nrm r.d ≤ N} → Σ d : S, QChar d.1 :=
    fun r => ⟨⟨r.1.d, r.2.1.1, r.2.2⟩, r.1.χ⟩
  refine Finite.of_injective f ?_
  rintro ⟨⟨d, hd, χ, hχ, hχs, hχu⟩, hx⟩ ⟨⟨e, he, ψ, hψ, hψs, hψu⟩, hy⟩ heq
  have hde : d = e := congrArg (fun a => a.1.1) heq
  subst e
  have hχψ : χ = ψ := eq_of_heq (Sigma.mk.inj heq).2
  subst ψ
  rfl

lemma of_eval {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1)
    {ξ : Ideal (𝓞 K) →*₀ ℂ} (heval : ∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z) :
    ∃ r : RealRay K, r.size = nrm d ∧ r.ξ = ξ := by
  have hu : ∀ u : (𝓞 K)ˣ, qCharEval χ u = 1 := by
    intro u
    have hs : spanI (u : 𝓞 K) = 1 := by
      rw [Ideal.one_eq_top]
      exact Ideal.span_singleton_eq_top.mpr u.isUnit
    rw [← heval _ u.ne_zero, hs, map_one]
  let r : RealRay K := ⟨d, hd, χ, hχ, hsq, hu⟩
  refine ⟨r, rfl, ?_⟩
  ext I
  by_cases hI : I = 0
  · rw [hI, map_zero, map_zero]
  rw [← spanI_gen I, r.eval _ (gen_ne_zero hI), heval _ (gen_ne_zero hI)]

def primitive (r : RealRay K) : RealRay K where
  d := qConductor r.hd r.χ
  hd := qConductor_ne_zero r.hd r.χ
  χ := qPrimitiveChar r.hd r.χ
  nonprincipal := qPrimitiveChar_ne_one r.hd r.nonprincipal
  quadratic := by
    apply qChangeLevel_injective r.hd (qConductor_dvd r.hd r.χ)
    rw [sq, qChangeLevel_mul, ← eq_qChangeLevel_qPrimitiveChar, ← sq, r.quadratic,
      qChangeLevel_one]
  units u := by
    rw [← qPrimitiveChar_eval_of_isCoprime r.hd r.χ (qIsCoprime_unit r.d u), r.units]

lemma primitive_isPrimitive (r : RealRay K) : r.primitive.Primitive :=
  ⟨qConductor_standard r.hd r.χ, qPrimitiveChar_isPrimitive r.hd r.χ⟩

lemma size_primitive_le (r : RealRay K) : r.primitive.size ≤ r.size := by
  change (nrm (qConductor r.hd r.χ) : ℝ) ≤ (nrm r.d : ℝ)
  exact_mod_cast qConductor_nrm_le r.hd r.χ

lemma eq_primitive (r : RealRay K) (I : Ideal (𝓞 K)) (h : IsCoprime I (spanI r.d)) :
    r.ξ I = r.primitive.ξ I := by
  by_cases hI : I = 0
  · rw [hI, map_zero, map_zero]
  rw [← spanI_gen I] at h ⊢
  rw [eval _ _ (gen_ne_zero hI), eval _ _ (gen_ne_zero hI)]
  exact qPrimitiveChar_eval_of_isCoprime r.hd r.χ (Ideal.isCoprime_span_singleton_iff _ _ |>.mp h)

lemma im_zero (r : RealRay K) (I : Ideal (𝓞 K)) : (r.ξ I).im = 0 := by
  rcases r.values I with h | h | h <;> simp only [h, Complex.zero_im, Complex.one_im,
    Complex.neg_im, neg_zero]

lemma local_nonneg (r : RealRay K) (I : Ideal (𝓞 K)) :
    0 ≤ (1 + r.ξ I).re ∧ (1 + r.ξ I).im = 0 := by
  rcases r.values I with h | h | h <;> simp [h]

lemma im_zero_L {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 1 ≤ C) (hray : RayBound K δ C M) (r : RealRay K) {x : ℝ} (hx : 1 - δ < x) :
    (qLFunction r.ξ (x : ℂ)).im = 0 := by
  have hi := qTail_integrable hδ hδ' (r.size_pow hC) (r.dirBound hray) zero_lt_one
    (s := (x : ℂ)) (by simpa using hx)
  have htail_im : (qTail r.ξ 1 (x : ℂ)).im = 0 := by
    unfold qTail
    change RCLike.im (∫ t in Set.Ioi (1 : ℝ), qDirSum r.ξ ⌊t⌋₊ * (t : ℂ) ^ (-((x : ℂ) + 1))) = 0
    rw [← integral_im hi]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : ((t : ℂ) ^ (-((x : ℂ) + 1))).im = 0 := by
      rw [show -((x : ℂ) + 1) = ((-(x + 1) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (zero_lt_one.trans ht).le, Complex.ofReal_im]
    have hs_im : (qDirSum r.ξ ⌊t⌋₊).im = 0 := by
      unfold qDirSum
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun I _ => r.im_zero I
    change (qDirSum r.ξ ⌊t⌋₊ * (t : ℂ) ^ (-((x : ℂ) + 1))).im = 0
    rw [Complex.mul_im, hp, hs_im, mul_zero, zero_mul, add_zero]
  unfold qLFunction
  simp [Complex.mul_im, htail_im]

private def logs (f : Ideal (𝓞 K) → ℂ) (n : ℕ) : ℂ :=
  if n ≤ 1 then 0 else
    (∑ I ∈ idealLayer K n, (vm I : ℂ) * f I) / (Real.log (n : ℝ) : ℂ)

omit [IsPrincipalIdealRing (𝓞 K)] in
private lemma logs_add (f g : Ideal (𝓞 K) → ℂ) :
    logs (f + g) = logs f + logs g := by
  funext n
  simp only [logs, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  split <;> simp

omit [IsPrincipalIdealRing (𝓞 K)] in
private lemma logs_nonneg {f : Ideal (𝓞 K) → ℂ}
    (hf : ∀ I, I ≠ 0 → 0 ≤ (f I).re ∧ (f I).im = 0) (n : ℕ) :
    0 ≤ (logs f n).re ∧ (logs f n).im = 0 := by
  unfold logs
  split
  · simp
  rename_i hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.re_sum, Complex.im_sum]
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun I hI => ?_), ?_⟩
  · rw [Complex.re_ofReal_mul]
    exact mul_nonneg (vm_nonneg I) (hf I (mem_idealLayer.mp hI).1).1
  · rw [Finset.sum_eq_zero, mul_zero]
    intro I hI
    rw [Complex.im_ofReal_mul, (hf I (mem_idealLayer.mp hI).1).2, mul_zero]

lemma logs_nonneg_single (r : RealRay K) (n : ℕ) :
    let b := qLogCoeff (idealOne K) + qLogCoeff r.ξ
    0 ≤ (b n).re ∧ (b n).im = 0 := by
  change 0 ≤ ((logs (idealOne K) + logs r.ξ) n).re ∧
    ((logs (idealOne K) + logs r.ξ) n).im = 0
  rw [← logs_add]
  apply logs_nonneg
  intro I hI
  rw [Pi.add_apply, idealOne_apply hI]
  exact r.local_nonneg _

lemma logs_nonneg_prod {r s : RealRay K} (hr : r.Primitive) (hs : s.Primitive)
    (h : r.size < s.size) (n : ℕ) :
    let b := qLogCoeff (idealOne K) + qLogCoeff r.ξ + qLogCoeff s.ξ +
      qLogCoeff (prod hr hs h).ξ
    0 ≤ (b n).re ∧ (b n).im = 0 := by
  change 0 ≤ ((logs (idealOne K) + logs r.ξ + logs s.ξ + logs (prod hr hs h).ξ) n).re ∧
    ((logs (idealOne K) + logs r.ξ + logs s.ξ + logs (prod hr hs h).ξ) n).im = 0
  rw [← logs_add, ← logs_add, ← logs_add]
  apply logs_nonneg
  intro I hI
  simp only [Pi.add_apply, idealOne_apply hI, eval_prod_ideal]
  have ha := r.local_nonneg I
  have hb := s.local_nonneg I
  rw [show 1 + r.ξ I + s.ξ I + r.ξ I * s.ξ I = (1 + r.ξ I) * (1 + s.ξ I) by ring,
    Complex.mul_re, Complex.mul_im, ha.2, hb.2, zero_mul, mul_zero, zero_mul, sub_zero, add_zero]
  exact ⟨mul_nonneg ha.1 hb.1, rfl⟩

lemma re_pos (r : RealRay K) {x : ℝ} (hx : 1 < x) :
    0 < (qLFunction r.ξ (x : ℂ)).re := by
  rw [qLFunction_eq_LSeries r.norm_le_one (by simpa using hx),
    LSeries_qDirCoeff_eq_exp_qLogCoeff r.norm_le_one (by simpa using hx)]
  have him : (LSeries (qLogCoeff r.ξ) (x : ℂ)).im = 0 := by
    have hs := LSeriesSummable_qLogCoeff r.norm_le_one (s := (x : ℂ)) (by simpa using hx)
    rw [LSeries, Complex.im_tsum hs]
    have hzero : ∀ n : ℕ, (LSeries.term (qLogCoeff r.ξ) (x : ℂ) n).im = 0 := by
      intro n
      by_cases hn1 : n ≤ 1
      · interval_cases n <;> simp [LSeries.term, qLogCoeff]
      have hn0 : n ≠ 0 := by omega
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      simp only [LSeries.term_of_ne_zero hn0, qLogCoeff, ite_eq_right hn1]
      have hcoeff_im : (qPrimeCoeff r.ξ n).im = 0 := by
        unfold qPrimeCoeff
        rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun z hz => ?_
        rw [Complex.mul_im, Complex.ofReal_im, zero_mul, r.im_zero z, mul_zero, add_zero]
      have hpow : (n : ℂ) ^ (x : ℂ) = (((n : ℝ) ^ x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnpos.le]
      have hreal : qPrimeCoeff r.ξ n = ((qPrimeCoeff r.ξ n).re : ℂ) :=
        Complex.ext rfl (by simp [hcoeff_im])
      rw [hreal, hpow, ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_im]
    simp_rw [hzero]
    simp
  rw [Complex.exp_re, him, Real.cos_zero, mul_one]
  exact Real.exp_pos _

lemma small_disk (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
    {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ T τ : ℝ, 0 < T ∧ 0 < τ ∧ τ ≤ 1 / 16 ∧ 8 * τ ≤ δ ∧
      ∀ r : RealRay K, ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ),
        ‖qLFunction r.ξ s‖ ≤ T * r.size ^ ε := by
  let b := ε / ((M : ℝ) + 1)
  have hb : 0 < b := by unfold b; positivity
  have hb1 : b ≤ 1 := by
    unfold b
    rw [div_le_iff₀ (by positivity)]
    linarith only [hε', Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨S, η, hS, hη, hsp⟩ := qLFunction_norm_small_power K hδ hδ' hb hb1
  let τ := min (δ / 8) (η / 4)
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτδ : 8 * τ ≤ δ := by linarith only [show τ ≤ δ / 8 from min_le_left _ _]
  have hτη : 4 * τ ≤ η := by linarith only [show τ ≤ η / 4 from min_le_right _ _]
  have hτ1 : τ ≤ 1 / 16 := by linarith only [hτδ, hδ']
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨S * (C * 6) ^ b, τ, by positivity, hτ, hτ1, hτδ, ?_⟩
  intro r s hs
  have hdist : ‖s - 2‖ ≤ 1 + 4 * τ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
  have hre : 1 - η ≤ s.re := by
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev, Complex.re_ofNat] at h
    linarith only [h, hdist, hτη]
  have hsn : ‖s‖ + 2 ≤ 6 := by
    have h := norm_add_le (s - 2) 2
    rw [sub_add_cancel, Complex.norm_ofNat] at h
    linarith only [h, hdist, hτ1]
  have hr := r.size_pos
  have hpow : (r.size ^ M) ^ b ≤ r.size ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    apply Real.rpow_le_rpow_of_exponent_le r.one_le_size
    unfold b
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [hε]
  refine (hsp r.ξ r.norm_le_one (r.size_pow hC) (r.dirBound hray) s hre).trans ?_
  calc S * (C * r.size ^ M * (‖s‖ + 2)) ^ b
      ≤ S * (C * r.size ^ M * 6) ^ b :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hsn (by positivity)) hb.le) hS.le
    _ = S * (C * 6) ^ b * (r.size ^ M) ^ b := by
      rw [show C * r.size ^ M * 6 = C * 6 * r.size ^ M by ring,
        Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    _ ≤ S * (C * 6) ^ b * r.size ^ ε :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma logs_absc {b : ℕ → ℂ} (hb : ∀ s : ℂ, 1 < s.re → LSeriesSummable b s) :
    LSeries.abscissaOfAbsConv b < (2 : ℝ) := by
  have h := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) (f := b) fun _ h => hb _ h
  exact h.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))

private lemma exp_single (p : ℕ) [Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    (r : RealRay K) (s : ℂ) (hs : 1 < s.re) :
    qZeta p s * qLFunction r.ξ s =
      Complex.exp (LSeries (qLogCoeff (idealOne K) + qLogCoeff r.ξ) s) := by
  have hξ₀ := norm_idealOne_le_one (K := K)
  rw [← LSeries_qRepCount_eq_qZeta K p hs, ← qDirCoeff_idealOne K,
    qLFunction_eq_LSeries r.norm_le_one hs,
    LSeries_qDirCoeff_eq_exp_qLogCoeff hξ₀ hs,
    LSeries_qDirCoeff_eq_exp_qLogCoeff r.norm_le_one hs,
    ← Complex.exp_add,
    LSeries_add (LSeriesSummable_qLogCoeff hξ₀ hs) (LSeriesSummable_qLogCoeff r.norm_le_one hs)]

private lemma exp_prod (p : ℕ) [Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    {r t : RealRay K} (hr : r.Primitive) (ht : t.Primitive) (h : r.size < t.size)
    (s : ℂ) (hs : 1 < s.re) :
    qZeta p s * (qLFunction r.ξ s * qLFunction t.ξ s * qLFunction (prod hr ht h).ξ s) =
      Complex.exp (LSeries (qLogCoeff (idealOne K) + qLogCoeff r.ξ + qLogCoeff t.ξ +
        qLogCoeff (prod hr ht h).ξ) s) := by
  have h₀ := LSeriesSummable_qLogCoeff (norm_idealOne_le_one (K := K)) hs
  have h₁ := LSeriesSummable_qLogCoeff r.norm_le_one hs
  have h₂ := LSeriesSummable_qLogCoeff t.norm_le_one hs
  have h₃ := LSeriesSummable_qLogCoeff (prod hr ht h).norm_le_one hs
  rw [← mul_assoc, ← mul_assoc, exp_single p r s hs,
    qLFunction_eq_LSeries t.norm_le_one hs, qLFunction_eq_LSeries (prod hr ht h).norm_le_one hs,
    LSeries_qDirCoeff_eq_exp_qLogCoeff t.norm_le_one hs,
    LSeries_qDirCoeff_eq_exp_qLogCoeff (prod hr ht h).norm_le_one hs,
    ← Complex.exp_add, ← Complex.exp_add,
    LSeries_add ((h₀.add h₁).add h₂) h₃, LSeries_add (h₀.add h₁) h₂]

private lemma nonneg_of_no_zero {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 1 ≤ C) (hray : RayBound K δ C M) (r : RealRay K) {β : ℝ}
    (hβ : 1 - δ < β) (hβ' : β < 1) (hnz : qLFunction r.ξ 1 ≠ 0)
    (hno : ∀ x : ℝ, β ≤ x → x < 1 → qLFunction r.ξ (x : ℂ) ≠ 0) :
    0 ≤ (qLFunction r.ξ (β : ℂ)).re := by
  by_contra! hneg
  have hcont : ContinuousOn (fun x : ℝ => (qLFunction r.ξ (x : ℂ)).re) (Set.Icc β 2) := by
    intro x hx
    have hd := qLFunction_differentiableAt hδ hδ' (r.size_pow hC) (r.dirBound hray)
      (s := (x : ℂ)) (by simpa using hβ.trans_le hx.1)
    exact (Complex.continuous_re.continuousAt.comp
      (hd.continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hmem : (0 : ℝ) ∈ Set.Icc (qLFunction r.ξ (β : ℂ)).re
      (qLFunction r.ξ ((2 : ℝ) : ℂ)).re := ⟨hneg.le, (r.re_pos (by norm_num)).le⟩
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (by linarith only [hβ']) hcont hmem
  have hx0' : qLFunction r.ξ (x : ℂ) = 0 :=
    Complex.ext (by simpa using hx0)
      (by simpa using im_zero_L hδ hδ' hC hray r (hβ.trans_le hx.1))
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · exact hno x hx.1 hlt hx0'
  · exact hnz (by simpa using hx0')
  · exact (r.re_pos hgt).ne hx0.symm

private def Comparison (p : ℕ) [Fact (p = 8)] [NeZero p] (r : RealRay K) (β τ η A W : ℝ) : Prop :=
  ∃ (P : ℂ → ℂ) (b : ℕ → ℂ),
    DifferentiableOn ℂ P {s : ℂ | 1 - 8 * τ < s.re} ∧
    (∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ), ‖P s‖ ≤ A * r.size ^ 2) ∧
    (∀ x : ℝ, 1 - 8 * τ < x → (P (x : ℂ)).im = 0) ∧
    (∀ s : ℂ, 1 < s.re → qZeta p s * P s = Complex.exp (LSeries b s)) ∧
    (∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0) ∧
    LSeries.abscissaOfAbsConv b < (2 : ℝ) ∧ 0 ≤ (P (β : ℂ)).re ∧
    (P 1).re ≤ W * r.size ^ η * ‖qLFunction r.ξ 1‖

set_option maxHeartbeats 600000 in
private lemma comparison_family (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    {δ C β₀ η T τ : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (hη : 0 < η) (hη' : η ≤ 1) (hT : 0 < T)
    (hτ : 0 < τ) (hτδ : 8 * τ ≤ δ) (hβ₀ : 1 - δ < β₀) (hβ₀' : β₀ < 1)
    (hbound : ∀ r : RealRay K, ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ),
      ‖qLFunction r.ξ s‖ ≤ T * r.size ^ η) :
    ∃ β A W Q₀ : ℝ, β₀ ≤ β ∧ β < 1 ∧ 0 ≤ A ∧ 0 < W ∧
      ∀ r : RealRay K, r.Primitive → Q₀ ≤ r.size → Comparison p r β τ η A W := by
  have hdiff : ∀ (r : RealRay K), DifferentiableOn ℂ (qLFunction r.ξ)
      {s : ℂ | 1 - 8 * τ < s.re} := by
    intro r s hs
    exact (qLFunction_differentiableAt hδ hδ' (r.size_pow hC) (r.dirBound hray)
      ((sub_le_sub_left hτδ 1).trans_lt hs)).differentiableWithinAt
  have him : ∀ (r : RealRay K), ∀ x : ℝ, 1 - 8 * τ < x →
      (qLFunction r.ξ (x : ℂ)).im = 0 :=
    fun r _ hx => im_zero_L hδ hδ' hC hray r ((sub_le_sub_left hτδ 1).trans_lt hx)
  have hlin : ∀ (r : RealRay K), ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ),
      ‖qLFunction r.ξ s‖ ≤ T * r.size := by
    intro r s hs
    refine (hbound r s hs).trans (mul_le_mul_of_nonneg_left ?_ hT.le)
    simpa using Real.rpow_le_rpow_of_exponent_le r.one_le_size hη'
  by_cases hex : ∃ r₀ : RealRay K, r₀.Primitive ∧
      ∃ β : ℝ, β₀ ≤ β ∧ β < 1 ∧ qLFunction r₀.ξ (β : ℂ) = 0
  · obtain ⟨r₀, hr₀, β, hβ, hβ', hzero⟩ := hex
    have hr₀pos := r₀.size_pos
    refine ⟨β, T ^ 3 * r₀.size ^ 2, (‖qLFunction r₀.ξ 1‖ + 1) * (T * r₀.size ^ η),
      r₀.size + 1, hβ, hβ', by positivity, by positivity, ?_⟩
    intro r hr hsize
    have h : r₀.size < r.size := by linarith only [hsize]
    let t := prod hr₀ hr h
    have hts : t.size = r₀.size * r.size := size_prod hr₀ hr h
    have hrpos := r.size_pos
    refine ⟨fun s => qLFunction r₀.ξ s * qLFunction r.ξ s * qLFunction t.ξ s,
      qLogCoeff (idealOne K) + qLogCoeff r₀.ξ + qLogCoeff r.ξ + qLogCoeff t.ξ,
      ((hdiff r₀).mul (hdiff r)).mul (hdiff t), ?_, ?_, exp_prod p hr₀ hr h,
      logs_nonneg_prod hr₀ hr h, logs_absc ?_, ?_, ?_⟩
    · intro s hs
      rw [norm_mul, norm_mul]
      refine (mul_le_mul (mul_le_mul (hlin r₀ s hs) (hlin r s hs)
        (norm_nonneg _) (by positivity)) (hlin t s hs) (norm_nonneg _) (by positivity)).trans ?_
      rw [hts]
      exact le_of_eq (by ring)
    · intro x hx
      simp [Complex.mul_im, him r₀ x hx, him r x hx, him t x hx]
    · intro s hs
      exact (((LSeriesSummable_qLogCoeff norm_idealOne_le_one hs).add
        (LSeriesSummable_qLogCoeff r₀.norm_le_one hs)).add
        (LSeriesSummable_qLogCoeff r.norm_le_one hs)).add
        (LSeriesSummable_qLogCoeff t.norm_le_one hs)
    · simp [hzero]
    · have h1 : (1 : ℂ) ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ) := by
        rw [Metric.mem_closedBall, dist_eq_norm, show (1 : ℂ) - 2 = -1 by ring, norm_neg, norm_one]
        linarith only [hτ]
      have ht := hbound t 1 h1
      rw [hts, Real.mul_rpow hr₀pos.le hrpos.le] at ht
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg _)) ht (norm_nonneg _) (by positivity)).trans ?_
      exact le_of_eq (by ring)
  · refine ⟨β₀, T, 1, 1, le_rfl, hβ₀', hT.le, zero_lt_one, ?_⟩
    intro r hr _
    have hnz := qLFunction_ne_zero_at_one_of_quadratic K p r.hd r.nonprincipal r.quadratic
      r.norm_le_one r.eval (qLFunction_differentiableAt hδ hδ' (r.size_pow hC)
        (r.dirBound hray) (by simp; linarith only [hδ])).continuousAt
    refine ⟨qLFunction r.ξ, qLogCoeff (idealOne K) + qLogCoeff r.ξ,
      hdiff r, ?_, him r, exp_single p r, r.logs_nonneg_single, logs_absc ?_,
      nonneg_of_no_zero hδ hδ' hC hray r hβ₀ hβ₀' hnz
        (fun x hx hx' hx0 => hex ⟨r, hr, x, hx, hx', hx0⟩), ?_⟩
    · intro s hs
      exact (hlin r s hs).trans (mul_le_mul_of_nonneg_left
        (by nlinarith only [r.one_le_size]) hT.le)
    · intro s hs
      exact (LSeriesSummable_qLogCoeff norm_idealOne_le_one hs).add
        (LSeriesSummable_qLogCoeff r.norm_le_one hs)
    · rw [one_mul]
      exact (Complex.re_le_norm _).trans
        (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow r.one_le_size hη.le))

set_option maxHeartbeats 600000 in
private lemma eventual_siegel (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c Q₀ : ℝ, 0 < c ∧ ∀ r : RealRay K, r.Primitive → Q₀ ≤ r.size →
      c * r.size ^ (-ε) ≤ ‖qLFunction r.ξ 1‖ := by
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  have hη' : η ≤ 1 := by unfold η; linarith only [hε']
  obtain ⟨T, τ, hT, hτ, hτ', hτδ, hbound⟩ := small_disk K hδ hδ' hC hray hη hη'
  obtain ⟨L, hf⟩ := (isCompact_closedBall (2 : ℂ) (7 / 4 : ℝ)).exists_bound_of_continuousOn
    (cycloFactor_differentiable p).continuous.continuousOn
  have hL : 0 ≤ L := (norm_nonneg _).trans (hf 2 (Metric.mem_closedBall_self (by norm_num)))
  obtain ⟨β₀, _, hβ₀, hneg⟩ := qZeta_re_neg_near_one p
  let βc := max (max (1 - 2 * τ) β₀) (1 - η / (5 / τ))
  have hβc : 1 - δ < βc :=
    lt_of_lt_of_le (by linarith only [hτ, hτδ] : 1 - δ < 1 - 2 * τ)
      ((le_max_left _ _).trans (le_max_left _ _))
  have hβc' : βc < 1 :=
    max_lt (max_lt (by linarith only [hτ]) hβ₀) (sub_lt_self _ (by positivity))
  obtain ⟨β, A, W, Q, hβ, hβ', hA, hW, hprod⟩ :=
    comparison_family K p hδ hδ' hC hray hη hη' hT hτ hτδ hβc hβc' hbound
  have hβlo : max (1 - 2 * τ) β₀ ≤ β := (le_max_left _ _).trans hβ
  have hβη : (5 / τ) * (1 - β) ≤ η := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    linarith only [show 1 - η / (5 / τ) ≤ β from (le_max_right _ _).trans hβ]
  let k := (1 - β) / (2 * (2 - β))
  have hk : 0 < k := div_pos (by linarith only [hβ']) (by linarith only [hβ'])
  let R := (cycloFactor p 1).re
  have hR : 0 < R := (cycloFactor_one_pos p).1
  let M₀ := 2 * (((17 * L + 2 * L / (4 * τ)) * A) / τ)
  refine ⟨k / (R * W), max Q (max 2 M₀), by positivity, ?_⟩
  intro r hr hQ
  obtain ⟨hsize, hsize'⟩ := max_le_iff.mp hQ
  obtain ⟨hsize₂, hsizeM⟩ := max_le_iff.mp hsize'
  obtain ⟨P, b, hdiff, hbnd, him, hexp, hnn, habsc, hPβ, hP1⟩ := hprod r hr hsize
  have hres : k * r.size ^ (-η) ≤ R * (P 1).re :=
    siegel_residue_lower (Z := qZeta p) (fun _ => rfl)
      (cycloFactor_differentiable p) (cycloFactor_one_pos p).2 hτ hτ' hL hf hneg
      hdiff hbnd him hexp hnn habsc hA hsize₂ hsizeM hβlo hβ' hβη hPβ
  have hsizepos := r.size_pos
  apply (mul_le_mul_iff_right₀ (show 0 < R * W * r.size ^ η by positivity)).mp
  calc R * W * r.size ^ η * (k / (R * W) * r.size ^ (-ε))
      = k * (r.size ^ η * r.size ^ (-ε)) := by field_simp
    _ = k * r.size ^ (-η) := by
      rw [← Real.rpow_add hsizepos, show η + -ε = -η by unfold η; ring]
    _ ≤ R * (P 1).re := hres
    _ ≤ R * (W * r.size ^ η * ‖qLFunction r.ξ 1‖) :=
      mul_le_mul_of_nonneg_left hP1 hR.le
    _ = R * W * r.size ^ η * ‖qLFunction r.ξ 1‖ := by ring

/-- The Estermann-Siegel lower bound for finite real Hecke characters. -/
theorem qLFunction_quadratic_siegel (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : RealRay K, r.Primitive →
      c * r.size ^ (-ε) ≤ ‖qLFunction r.ξ 1‖ := by
  obtain ⟨c, Q, hc, hlarge⟩ := eventual_siegel K p hδ hδ' hC hray hε hε'
  have hnz (r : RealRay K) : qLFunction r.ξ 1 ≠ 0 :=
    qLFunction_ne_zero_at_one_of_quadratic K p r.hd r.nonprincipal r.quadratic
      r.norm_le_one r.eval (qLFunction_differentiableAt hδ hδ' (r.size_pow hC)
        (r.dirBound hray) (by simp; linarith only [hδ])).continuousAt
  obtain ⟨c', hc', hsmall⟩ := OAI.LargePrimeGaps.finite_positive_lower
    (finite_primitive K ⌈Q⌉₊).toFinset (fun r => ‖qLFunction r.ξ 1‖)
    (fun r _ => norm_pos_iff.mpr (hnz r))
  refine ⟨min c c', lt_min hc hc', ?_⟩
  intro r hr
  by_cases h : Q ≤ r.size
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg r.size_pos.le _)).trans
      (hlarge r hr h)
  have hn : nrm r.d ≤ ⌈Q⌉₊ := by
    have : (nrm r.d : ℝ) ≤ (⌈Q⌉₊ : ℝ) := (le_of_not_ge h).trans (Nat.le_ceil Q)
    exact_mod_cast this
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos r.one_le_size (neg_nonpos.mpr hε.le)
  exact (mul_le_of_le_one_right (lt_min hc hc').le hpow).trans
    ((min_le_right _ _).trans (hsmall r (((finite_primitive K ⌈Q⌉₊).mem_toFinset).mpr ⟨hr, hn⟩)))

end RealRay

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SWLine (Apache-2.0). -/

/- Adapted from zc635, QGold5SiegelWalfisz1, Apache-2.0.
Uniform lower bounds at the edge of the convergence half-plane.
The square of a character may be replaced by the full principal series on the primes
of bad reduction when applying the positivity inequality. -/

open NumberField Complex Real MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace CMGold

/-- The two cases for the square are handled on distinct levels. -/
structure LineReady {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
    (δ D : ℝ) (ξ : Ideal (𝓞 K) →*₀ ℂ) : Prop where
  one_le : 1 ≤ D
  norm_le : ∀ I, ‖ξ I‖ ≤ 1
  bound : DirBound ξ δ D
  square : (∃ ξ₂ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ₂ I‖ ≤ 1) ∧
    (∀ I, ξ₂ I = ξ I ^ 2) ∧ DirBound ξ₂ δ D) ∨
    ∃ r : RealRay K, r.Primitive ∧ r.size ≤ D ∧ ξ = r.ξ

private def PoleBound (g : ℂ → ℂ) (t R : ℝ) : Prop :=
  ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
    ‖g s‖ ≤ R * (1 + 1 / ‖s - 1‖)

private structure LineBounds (f g Z : ℂ → ℂ) (t R : ℝ) : Prop where
  diff : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ f s
  deriv_le : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv f s‖ ≤ R
  first : PoleBound Z t R
  second : PoleBound g t R
  product : ∀ σ : ℝ, 1 < σ →
    1 ≤ ‖Z (σ : ℂ)‖ ^ 3 * ‖f ((σ : ℂ) + I * t)‖ ^ 4 * ‖g ((σ : ℂ) + 2 * I * t)‖

private lemma PoleBound.eval {g : ℂ → ℂ} {t R u δ : ℝ} (hb : PoleBound g t R)
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hu : |u| ≤ 2 * |t|) :
    ‖g (((1 + δ : ℝ) : ℂ) + I * u)‖ ≤ 2 * R / δ := by
  have hcast : ((1 + δ : ℝ) : ℂ) + I * u = (1 : ℂ) + δ + I * u := by push_cast; ring
  rw [hcast]
  have hs : 1 < ((1 : ℂ) + δ + I * u).re := by simp; linarith only [hδ]
  have hn : δ ≤ ‖(1 : ℂ) + δ + I * u - 1‖ := by
    simpa using Complex.re_le_norm ((1 : ℂ) + δ + I * u - 1)
  have hfrac : 1 / ‖(1 : ℂ) + δ + I * u - 1‖ ≤ 1 / δ :=
    div_le_div_of_nonneg_left zero_le_one hδ hn
  have h12 : 1 + 1 / δ ≤ 2 / δ := by
    rw [le_div_iff₀ hδ, add_mul, one_mul, one_div_mul_cancel hδ.ne']; linarith only [hδ1]
  refine (hb _ hs (OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 hu)).trans ?_
  exact (mul_le_mul_of_nonneg_left ((add_le_add le_rfl hfrac).trans h12) hR.le).trans_eq
    (by ring)

private lemma qLine_lipschitz {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖ + 2 ≤ 4 * (|t| + 2)) (hwn : ‖w‖ + 2 ≤ 4 * (|t| + 2)) :
    ‖f z - f w‖ ≤ D * ‖z - w‖ := by
  let S : Set ℂ := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4 * (|t| + 2) - 2)
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := S) (fun s hs => hf s hs.1) ?_ hS
    ⟨hw, by simp [Metric.mem_closedBall, dist_zero_right]; linarith only [hwn]⟩
    ⟨hz, by simp [Metric.mem_closedBall, dist_zero_right]; linarith only [hzn]⟩
  intro s hs
  exact hb s hs.1 (by have := hs.2; simp only [Metric.mem_closedBall, dist_zero_right] at this; linarith only [this])


set_option maxHeartbeats 500000 in
private lemma qNonprincipal_line_lower_aux {f g Z : ℂ → ℂ} {t c K P : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hb : LineBounds f g Z t (K * P))
    (hsi : c / P ≤ ‖f 1‖ ∨
      ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖g s‖ ≤ K * P) :
    min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9 ≤ ‖f (1 + I * t)‖ := by
  have hK0 : 0 < K := by linarith only [hK]
  have hP0 : 0 < P := by linarith only [hP]
  have hKP : 1 ≤ K * P := one_le_mul_of_one_le_of_one_le hK hP
  have hn0 : ‖(1 : ℂ) + I * t‖ + 2 ≤ 4 * (|t| + 2) := by
    simpa using OAI.LargePrimeGaps.line_sample_norm (t := t) (u := t) (δ := 0) le_rfl zero_le_one
      (by linarith only [abs_nonneg t])
  have hn1 : ‖(1 : ℂ)‖ + 2 ≤ 4 * (|t| + 2) := by norm_num; linarith only [abs_nonneg t]
  by_cases hsmall : c / P ≤ ‖f 1‖ ∧ |t| ≤ c / (2 * K * P ^ 2)
  · have hdiff := qLine_lipschitz hb.diff hb.deriv_le (z := 1) (w := 1 + I * t)
      (by simp) (by simp) hn1 hn0
    have hnorm : ‖(1 : ℂ) - (1 + I * t)‖ = |t| := by
      rw [show (1 : ℂ) - (1 + I * t) = -(I * t) by ring, norm_neg, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm] at hdiff
    have hdiff' : ‖f 1 - f (1 + I * t)‖ ≤ c / (2 * P) := by
      calc ‖f 1 - f (1 + I * t)‖
          ≤ K * P * |t| := hdiff
        _ ≤ K * P * (c / (2 * K * P ^ 2)) := mul_le_mul_of_nonneg_left hsmall.2 (by positivity)
        _ = c / (2 * P) := by field_simp [hK0.ne', hP0.ne']
    have hval : c / (2 * P) ≤ ‖f (1 + I * t)‖ := by
      have htri := norm_add_le (f 1 - f (1 + I * t)) (f (1 + I * t))
      rw [sub_add_cancel] at htri
      have hsi' := hsmall.1
      have heq : c / P = 2 * (c / (2 * P)) := by ring
      rw [heq] at hsi'
      linarith only [htri, hdiff', hsi']
    have hP9 : P ≤ P ^ 9 := by simpa using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 9 by norm_num)
    calc min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9
        ≤ (c / 2) / P ^ 9 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (c / 2) / P := div_le_div_of_nonneg_left (by positivity) hP0 hP9
      _ = c / (2 * P) := by ring
      _ ≤ ‖f (1 + I * t)‖ := hval
  · have hE_ge1 : 1 ≤ (K + K ^ 2 / c) * P ^ 3 :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hK, div_pos (pow_pos hK0 2) hc]) (one_le_pow₀ hP)
    have hLo : 1 / (256 * (K * P) ^ 6 * ((K + K ^ 2 / c) * P ^ 3)) ≤ ‖f (1 + I * t)‖ := by
      refine OAI.LargePrimeGaps.three_four_one_lower (norm_nonneg _) hKP hE_ge1 fun δ hδ hδ1 => ?_
      have hrδ : ((1 : ℂ) + δ + I * t).re = 1 + δ := by simp
      have hrδ2 : ((1 : ℂ) + δ + 2 * I * t).re = 1 + δ := by simp
      have hnδ := OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := t)
        (by linarith only [abs_nonneg t])
      have hnδ2 : ‖(1 : ℂ) + δ + 2 * I * t‖ + 2 ≤ 4 * (|t| + 2) := by
        simpa only [show I * ((2 * t : ℝ) : ℂ) = 2 * I * t by push_cast; ring] using
          OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := 2 * t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖Z ((1 + δ : ℝ) : ℂ)‖ ≤ 2 * (K * P) / δ := by
        simpa using hb.first.eval (u := 0) (zero_lt_one.trans_le hKP) hδ hδ1 (by simp)
      have hLχ : ‖f (((1 + δ : ℝ) : ℂ) + I * t)‖ ≤
          ‖f (1 + I * t)‖ + (K * P) * δ := by
        have hcast : ((1 + δ : ℝ) : ℂ) + I * t = (1 : ℂ) + δ + I * t := by push_cast; ring
        rw [hcast]
        have hl := qLine_lipschitz hb.diff hb.deriv_le (z := 1 + δ + I * t) (w := 1 + I * t)
          (by rw [hrδ]; linarith only [hδ]) (by simp) hnδ hn0
        have hden : ‖(1 : ℂ) + δ + I * t - (1 + I * t)‖ = δ := by
          rw [show (1 : ℂ) + δ + I * t - (1 + I * t) = (δ : ℂ) by ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
        rw [hden] at hl
        have ht := norm_add_le (f (1 + δ + I * t) - f (1 + I * t))
          (f (1 + I * t))
        rw [sub_add_cancel] at ht
        linarith only [ht, hl]
      have hL2 : ‖g (((1 + δ : ℝ) : ℂ) + 2 * I * t)‖ ≤
          (K + K ^ 2 / c) * P ^ 3 := by
        have hcast : ((1 + δ : ℝ) : ℂ) + 2 * I * t = (1 : ℂ) + δ + 2 * I * t := by push_cast; ring
        rw [hcast]
        have hP3 : P ≤ P ^ 3 := by simpa using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 3 by norm_num)
        rcases hsi with hχ2 | hsec
        · have ht : c / (2 * K * P ^ 2) < |t| := lt_of_not_ge fun ht => hsmall ⟨hχ2, ht⟩
          have ht0 : 0 < |t| := lt_trans (by positivity : 0 < c / (2 * K * P ^ 2)) ht
          have h1 := hb.second (1 + δ + 2 * I * t) (by rw [hrδ2]; linarith only [hδ]) hnδ2
          have hn : 2 * |t| ≤ ‖(1 : ℂ) + δ + 2 * I * t - 1‖ := by
            have h := Complex.abs_im_le_norm ((1 : ℂ) + δ + 2 * I * t - 1)
            simpa [abs_mul] using h
          have hfrac : 1 / ‖(1 : ℂ) + δ + 2 * I * t - 1‖ ≤ K * P ^ 2 / c := by
            refine (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 2 * |t|) hn).trans ?_
            rw [div_le_iff₀ (by positivity : 0 < 2 * |t|)]
            have ht' := (div_lt_iff₀ (by positivity : 0 < 2 * K * P ^ 2)).1 ht
            rw [div_mul_eq_mul_div, le_div_iff₀ hc]
            nlinarith only [ht', hc]
          calc ‖g (1 + δ + 2 * I * t)‖
              ≤ K * P * (1 + 1 / ‖(1 : ℂ) + δ + 2 * I * t - 1‖) := h1
            _ ≤ K * P * (1 + K * P ^ 2 / c) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl hfrac) (by positivity)
            _ = K * P + (K ^ 2 / c) * P ^ 3 := by ring
            _ ≤ K * P ^ 3 + (K ^ 2 / c) * P ^ 3 :=
                (add_le_add (mul_le_mul_of_nonneg_left hP3 hK0.le) le_rfl)
            _ = (K + K ^ 2 / c) * P ^ 3 := by ring
        · have h1 := hsec (1 + δ + 2 * I * t) (by rw [hrδ2]; linarith only [hδ]) hnδ2
          have hKc_nn : 0 ≤ (K ^ 2 / c) * P ^ 3 := by positivity
          have hKP3 : K * P ≤ K * P ^ 3 := mul_le_mul_of_nonneg_left hP3 hK0.le
          linarith only [h1, hKP3, hKc_nn]
      have hprod := hb.product (1 + δ) (by linarith only [hδ])
      exact hprod.trans (by gcongr)
    calc min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9
        ≤ (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 / (256 * (K * P) ^ 6 * ((K + K ^ 2 / c) * P ^ 3)) := by
            field_simp [hK0.ne', hP0.ne', hc.ne']
      _ ≤ ‖f (1 + I * t)‖ := hLo


private lemma qInterior_lower {f g Z : ℂ → ℂ} {t K P δ : ℝ} (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hb : LineBounds f g Z t (K * P)) :
    δ / (2 * K * P) ≤ ‖f (1 + δ + I * t)‖ := by
  have hKP : 1 ≤ K * P := one_le_mul_of_one_le_of_one_le hK hP
  have hKP0 := zero_lt_one.trans_le hKP
  have h0 : ‖Z ((1 + δ : ℝ) : ℂ)‖ ≤ 2 * K * P / δ := by
    simpa only [Complex.ofReal_zero, mul_zero, add_zero, mul_assoc] using
      hb.first.eval (u := 0) hKP0 hδ hδ1 (by simp)
  have h2 : ‖g (((1 + δ : ℝ) : ℂ) + 2 * I * t)‖ ≤ 2 * K * P / δ := by
    rw [mul_assoc (2 : ℝ) K P]
    simpa only [show I * ((2 * t : ℝ) : ℂ) = 2 * I * t by push_cast; ring] using
      hb.second.eval (u := 2 * t) hKP0 hδ hδ1 (by rw [abs_mul]; norm_num)
  have hprod := hb.product (1 + δ) (by linarith only [hδ])
  have hcast : ((1 + δ : ℝ) : ℂ) + I * t = (1 : ℂ) + δ + I * t := by push_cast; ring
  rw [hcast] at hprod
  have hu : 1 ≤ (2 * K * P / δ) ^ 3 * ‖f (1 + δ + I * t)‖ ^ 4 * (2 * K * P / δ) :=
    hprod.trans (by gcongr)
  have hp : (1 : ℝ) ^ 4 ≤ ((2 * K * P / δ) * ‖f (1 + δ + I * t)‖) ^ 4 := by
    convert hu using 1 <;> ring
  have hv := le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) hp
  rw [div_le_iff₀ (by positivity : 0 < 2 * K * P)]
  have heq : (2 * K * P / δ) * ‖f (1 + δ + I * t)‖ =
      ‖f (1 + δ + I * t)‖ * (2 * K * P) / δ := by ring
  rw [heq] at hv
  simpa only [one_mul] using (le_div_iff₀ hδ).1 hv


private lemma qNonprincipal_strip_lower_aux {f g Z : ℂ → ℂ} {t c K P δ : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hP : 1 ≤ P) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hb : LineBounds f g Z t (K * P)) (hl : c / P ≤ ‖f (1 + I * t)‖) :
    (c / (4 * K ^ 2)) / P ^ 3 ≤ ‖f (1 + δ + I * t)‖ := by
  have hK0 : 0 < K := by linarith only [hK]
  have hP0 : 0 < P := by linarith only [hP]
  by_cases hnear : δ ≤ c / (2 * K * P ^ 2)
  · have hn0 : ‖(1 : ℂ) + I * t‖ + 2 ≤ 4 * (|t| + 2) := by
      simpa using OAI.LargePrimeGaps.line_sample_norm (t := t) (u := t) (δ := 0) le_rfl zero_le_one
        (by linarith only [abs_nonneg t])
    have hnδ := OAI.LargePrimeGaps.line_sample_norm hδ hδ1 (t := t) (u := t)
      (by linarith only [abs_nonneg t])
    have hdif := qLine_lipschitz hb.diff hb.deriv_le
      (z := 1 + I * t) (w := 1 + δ + I * t) (by simp) (by simp; linarith only [hδ]) hn0 hnδ
    have hnorm : ‖(1 : ℂ) + I * t - (1 + δ + I * t)‖ = δ := by
      rw [show (1 : ℂ) + I * t - (1 + δ + I * t) = -(δ : ℂ) by ring, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖f (1 + I * t) - f (1 + δ + I * t)‖ ≤ c / (2 * P) := by
      calc ‖f (1 + I * t) - f (1 + δ + I * t)‖
          ≤ K * P * δ := hdif
        _ ≤ K * P * (c / (2 * K * P ^ 2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = c / (2 * P) := by field_simp [hK0.ne', hP0.ne']
    have htri := norm_add_le (f (1 + I * t) - f (1 + δ + I * t))
      (f (1 + δ + I * t))
    rw [sub_add_cancel] at htri
    have hva : c / (2 * P) ≤ ‖f (1 + δ + I * t)‖ := by
      have heq : c / P = 2 * (c / (2 * P)) := by ring
      rw [heq] at hl
      linarith only [htri, hdb, hl]
    refine le_trans ?_ hva
    rw [div_div]
    refine div_le_div_of_nonneg_left hc.le (by positivity) ?_
    have hP3 : P ≤ P ^ 3 := by simpa using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 3 by norm_num)
    have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    have h1 : 2 * P ≤ 4 * K ^ 2 * P := by nlinarith only [hK2, hP0]
    have h2 : 4 * K ^ 2 * P ≤ 4 * K ^ 2 * P ^ 3 :=
      mul_le_mul_of_nonneg_left hP3 (by positivity)
    linarith only [h1, h2]
  · have hδ0 : 0 < δ := lt_trans (by positivity : 0 < c / (2 * K * P ^ 2)) (lt_of_not_ge hnear)
    refine le_trans ?_ (qInterior_lower hK hP hδ0 hδ1 hb)
    calc (c / (4 * K ^ 2)) / P ^ 3 = (c / (2 * K * P ^ 2)) / (2 * K * P) := by
          field_simp [hK0.ne', hP0.ne']; ring
      _ ≤ δ / (2 * K * P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)

private lemma principal_upper (p : ℕ) [Fact (p = 8)] [NeZero p] {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, 1 < s.re →
      ‖qZeta p s‖ ≤ B * (‖s‖ + 2) ^ ε * (1 + 1 / ‖s - 1‖) := by
  obtain ⟨B, hB, hb⟩ := cycloFactor_norm_small_power p (ε := ε / 2)
    (by positivity) (by linarith only [hε'])
  obtain ⟨Z, hZ, hz⟩ := OAI.LargePrimeGaps.zetaRegular_bounds (ε := ε / 4)
    (by positivity) (by linarith only [hε'])
  have hZpos := zero_lt_one.trans_le hZ
  refine ⟨Z * B, by positivity, ?_⟩
  intro s hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hreg := (hz s (by linarith only [hs, hε])).1
  rw [show 2 * (ε / 4) = ε / 2 by ring] at hreg
  have hge : 1 ≤ Z * (‖s‖ + 2) ^ (ε / 2) :=
    one_le_mul_of_one_le_of_one_le hZ
      (Real.one_le_rpow (by linarith only [norm_nonneg s]) (by positivity))
  have hζ : ‖riemannZeta s‖ ≤ Z * (‖s‖ + 2) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) := by
    rw [show riemannZeta s = OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1) from by
      have h := OAI.LargePrimeGaps.zetaRegular_eq (zero_lt_one.trans hs) hs1
      linear_combination -h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_one, mul_add, mul_one]
    exact add_le_add hreg (le_mul_of_one_le_left (by positivity) hge)
  rw [qZeta, norm_mul]
  refine (mul_le_mul hζ (hb s hs.le) (norm_nonneg _) (by positivity)).trans_eq ?_
  calc Z * (‖s‖ + 2) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) * (B * (‖s‖ + 2) ^ (ε / 2))
      = Z * B * ((‖s‖ + 2) ^ (ε / 2) * (‖s‖ + 2) ^ (ε / 2)) * (1 + 1 / ‖s - 1‖) := by ring
    _ = _ := by rw [← Real.rpow_add (by positivity), add_halves]

private lemma sample_scale {D ε : ℝ} (hD : 1 ≤ D) (hε : 0 < ε) (t : ℝ) {s : ℂ}
    (hn : ‖s‖ + 2 ≤ 4 * (|t| + 2)) :
    (D * (‖s‖ + 2)) ^ ε ≤ (4 : ℝ) ^ ε * (D * (|t| + 2)) ^ ε := by
  have hD0 := zero_lt_one.trans_le hD
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hε.le
  exact (mul_le_mul_of_nonneg_left hn hD0.le).trans_eq (by ring)

private lemma qLine_upper_bounds (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact (p = 8)] [NeZero p] {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ D : ℝ, 1 ≤ D → ∀ t : ℝ,
      (∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) → DirBound ξ δ D →
        ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
          ‖qLFunction ξ s‖ ≤ A * (D * (|t| + 2)) ^ ε ∧
          ‖deriv (qLFunction ξ) s‖ ≤ A * (D * (|t| + 2)) ^ ε) ∧
      PoleBound (qZeta p) t (A * (D * (|t| + 2)) ^ ε) := by
  obtain ⟨U, η, hU, hη, hu⟩ := deriv_qLFunction_norm_small_power K hδ hδ' hε hε'
  obtain ⟨B, hB, hb⟩ := principal_upper p hε hε'
  let A := max 1 (max (U * 4 ^ ε) (B * 4 ^ ε))
  refine ⟨A, le_max_left _ _, ?_⟩
  intro D hD t
  have hD0 := zero_lt_one.trans_le hD
  have ha {W : ℝ} (hW : 0 < W) (hW' : W * 4 ^ ε ≤ A) {s : ℂ}
      (hn : ‖s‖ + 2 ≤ 4 * (|t| + 2)) :
      W * (D * (‖s‖ + 2)) ^ ε ≤ A * (D * (|t| + 2)) ^ ε := by
    refine (mul_le_mul_of_nonneg_left (sample_scale hD hε t hn) hW.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hW' (by positivity)
  constructor
  · intro ξ hξ hd s hs hn
    have h := hu ξ hξ hD hd s (by linarith only [hs, hη])
    have h' := ha hU ((le_max_left _ _).trans (le_max_right _ _)) hn
    exact ⟨h.1.trans h', h.2.trans h'⟩
  · intro s hs hn
    refine (hb s hs).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine le_trans ?_ (ha hB ((le_max_right _ _).trans (le_max_right _ _)) hn)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (le_mul_of_one_le_left (by positivity) hD) hε.le) hB.le

private lemma three_four_one (p : ℕ) [Fact (p = 8)] [NeZero p]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ξ ξ₂ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ I, ‖ξ I‖ ≤ 1) (hξ₂ : ∀ I, ‖ξ₂ I‖ ≤ 1)
    (hsq : ∀ I, ξ I ≠ 0 → ξ₂ I = ξ I ^ 2) (t σ : ℝ) (hσ : 1 < σ) :
    1 ≤ ‖qZeta p (σ : ℂ)‖ ^ 3 * ‖qLFunction ξ ((σ : ℂ) + I * t)‖ ^ 4 *
      ‖LSeries (qDirCoeff ξ₂) ((σ : ℂ) + 2 * I * t)‖ := by
  rw [← LSeries_qRepCount_eq_qZeta K p (by simpa using hσ),
    qLFunction_eq_LSeries hξ (by simp; linarith only [hσ])]
  exact qLSeries_three_four_one hξ hξ₂ hsq hσ t

private lemma sample_one_le {D : ℝ} (hD : 1 ≤ D) (t : ℝ) : 1 ≤ D * (|t| + 2) :=
  one_le_mul_of_one_le_of_one_le hD (by linarith only [abs_nonneg t])

private lemma qLine_family (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ A c : ℝ, 1 ≤ A ∧ 0 < c ∧ ∀ D ξ, LineReady (K := K) δ D ξ → ∀ t : ℝ,
      ∃ g : ℂ → ℂ, LineBounds (qLFunction ξ) g (qZeta p) t (A * (D * (|t| + 2)) ^ ε) ∧
      (c / (D * (|t| + 2)) ^ ε ≤ ‖qLFunction ξ 1‖ ∨
        ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
          ‖g s‖ ≤ A * (D * (|t| + 2)) ^ ε) := by
  obtain ⟨A, hA, hup⟩ := qLine_upper_bounds K p hδ hδ' hε hε'
  obtain ⟨c, hc, hl⟩ := RealRay.qLFunction_quadratic_siegel K p hδ hδ' hC hray hε hε'
  refine ⟨A, c, hA, hc, ?_⟩
  intro D ξ h t
  have hD := h.one_le
  have hX := sample_one_le hD t
  have hXpos := zero_lt_one.trans_le hX
  have hApos := zero_lt_one.trans_le hA
  obtain ⟨hmode, hpr⟩ := hup D hD t
  have hdiff : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ (qLFunction ξ) s :=
    fun _ hs => qLFunction_differentiableAt hδ hδ' hD h.bound (by linarith only [hs, hδ])
  have hderiv : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
      ‖deriv (qLFunction ξ) s‖ ≤ A * (D * (|t| + 2)) ^ ε :=
    fun s hs hn => (hmode ξ h.norm_le h.bound s hs hn).2
  rcases h.square with ⟨ξ₂, hξ₂, hsq, hb₂⟩ | ⟨r, hr, hsize, rfl⟩
  · have hsec : ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
        ‖LSeries (qDirCoeff ξ₂) s‖ ≤ A * (D * (|t| + 2)) ^ ε := by
      intro s hs hn
      rw [← qLFunction_eq_LSeries hξ₂ hs]
      exact (hmode ξ₂ hξ₂ hb₂ s hs.le hn).1
    refine ⟨LSeries (qDirCoeff ξ₂), ⟨hdiff, hderiv, hpr, ?_,
      three_four_one p h.norm_le hξ₂ (fun I _ => hsq I) t⟩, Or.inr hsec⟩
    intro s hs hn
    exact (hsec s hs hn).trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity)))
  · have hsq : ∀ I, r.ξ I ≠ 0 → idealOne K I = r.ξ I ^ 2 := by
      intro I hI
      have hn : I ≠ 0 := fun he => hI (he ▸ map_zero _)
      rw [idealOne_apply hn]
      rcases r.values I with he | he | he
      · exact (hI he).elim
      · rw [he, one_pow]
      · rw [he, neg_sq, one_pow]
    refine ⟨qZeta p, ⟨hdiff, hderiv, hpr, hpr, ?_⟩, Or.inl ?_⟩
    · intro σ hσ
      have h3 := three_four_one p r.norm_le_one (norm_idealOne_le_one (K := K)) hsq t σ hσ
      rw [qDirCoeff_idealOne, LSeries_qRepCount_eq_qZeta K p (by simp; linarith only [hσ])] at h3
      exact h3
    · have hsize' := hsize.trans (le_mul_of_one_le_right (zero_lt_one.trans_le hD).le
        (by linarith only [abs_nonneg t] : 1 ≤ |t| + 2))
      rw [div_eq_mul_inv, ← Real.rpow_neg hXpos.le]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos r.size_pos
        hsize' (neg_nonpos.mpr hε.le)) hc.le).trans (hl r hr)

/-- Lower bound on the vertical line through one. -/
lemma qLFunction_line_lower (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ D ξ, LineReady (K := K) δ D ξ → ∀ t : ℝ,
      c * (D * (|t| + 2)) ^ (-ε) ≤ ‖qLFunction ξ (1 + I * t)‖ := by
  obtain ⟨A, c, hA, hc, hb⟩ := qLine_family K p hδ hδ' hC hray (ε := ε / 9)
    (by positivity) (by linarith only [hε'])
  have hApos := zero_lt_one.trans_le hA
  refine ⟨min (c / 2) (1 / (256 * A ^ 6 * (A + A ^ 2 / c))), by positivity, ?_⟩
  intro D ξ h t
  obtain ⟨g, hg, hsi⟩ := hb D ξ h t
  have hX := sample_one_le h.one_le t
  have hXpos := zero_lt_one.trans_le hX
  have hp : 1 ≤ (D * (|t| + 2)) ^ (ε / 9) := Real.one_le_rpow hX (by positivity)
  have hl := qNonprincipal_line_lower_aux hc hA hp hg hsi
  have heq : ((D * (|t| + 2)) ^ (ε / 9)) ^ 9 = (D * (|t| + 2)) ^ ε := by
    rw [← Real.rpow_mul_natCast hXpos.le]
    congr 1; push_cast; ring
  rw [heq] at hl
  simpa only [Real.rpow_neg hXpos.le, div_eq_mul_inv] using hl

/-- Uniform lower bound on the closed strip from one to two. -/
theorem qLFunction_strip_lower (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ D ξ, LineReady (K := K) δ D ξ → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      c * (D * (|t| + 2)) ^ (-ε) ≤ ‖qLFunction ξ ((σ : ℂ) + I * t)‖ := by
  obtain ⟨A, _, hA, _, hb⟩ := qLine_family K p hδ hδ' hC hray (ε := ε / 3)
    (by positivity) (by linarith only [hε'])
  obtain ⟨c, hc, hline⟩ := qLFunction_line_lower K p hδ hδ' hC hray (ε := ε / 3)
    (by positivity) (by linarith only [hε'])
  have hApos := zero_lt_one.trans_le hA
  refine ⟨c / (4 * A ^ 2), by positivity, ?_⟩
  intro D ξ h σ t hσ hσ'
  obtain ⟨g, hg, _⟩ := hb D ξ h t
  have hX := sample_one_le h.one_le t
  have hXpos := zero_lt_one.trans_le hX
  have hp : 1 ≤ (D * (|t| + 2)) ^ (ε / 3) := Real.one_le_rpow hX (by positivity)
  have hl : c / (D * (|t| + 2)) ^ (ε / 3) ≤ ‖qLFunction ξ (1 + I * t)‖ := by
    simpa only [Real.rpow_neg hXpos.le, div_eq_mul_inv] using hline D ξ h t
  have haux := qNonprincipal_strip_lower_aux hc hA hp (δ := σ - 1)
    (by linarith only [hσ]) (by linarith only [hσ']) hg hl
  have heq : ((D * (|t| + 2)) ^ (ε / 3)) ^ 3 = (D * (|t| + 2)) ^ ε := by
    rw [← Real.rpow_mul_natCast hXpos.le]
    congr 1; push_cast; ring
  have hs : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) + I * t = (σ : ℂ) + I * t := by push_cast; ring
  rw [heq, hs] at haux
  simpa only [Real.rpow_neg hXpos.le, div_eq_mul_inv] using haux

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SWDerivative (Apache-2.0). -/

/- Adapted from zc635, QGold5SiegelWalfisz1, Apache-2.0.
Cauchy estimates for the Riesz transform with a field-dependent radius. -/

open NumberField Complex Real
open scoped Classical
noncomputable section
namespace CMGold

lemma qLFunction_ne_zero_of_one_le_re (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) {D ξ} (h : LineReady (K := K) δ D ξ)
    {s : ℂ} (hs : 1 ≤ s.re) : qLFunction ξ s ≠ 0 := by
  rcases hs.eq_or_lt with hs | hs
  · obtain ⟨c, hc, hline⟩ := qLFunction_line_lower K p hδ hδ' hC hray zero_lt_one le_rfl
    have h0 := hline D ξ h s.im
    have heq : (1 : ℂ) + I * (s.im : ℂ) = s := by
      apply Complex.ext <;> simp [← hs]
    rw [heq] at h0
    have hDpos := zero_lt_one.trans_le h.one_le
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h0)
  · rw [qLFunction_eq_LSeries h.norm_le hs]
    exact LSeries_qDirCoeff_ne_zero h.norm_le hs

lemma qLogRiesz_analyticAt (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (D : ℝ) (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (h : LineReady δ D ξ) (s : ℂ) (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) s := by
  have hf := qLFunction_analyticAt hδ hδ' h.one_le h.bound
    (s := s) (by linarith only [hδ, hs])
  have hne := qLFunction_ne_zero_of_one_le_re K p hδ hδ' hC hray h hs
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s + 1 ≠ 0 := fun he => by
    have := congrArg Complex.re he; simp at this; linarith only [this, hs]
  unfold OAI.LargePrimeGaps.logRiesz
  exact ((hf.deriv.neg.div hf hne).div (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
    (mul_ne_zero hs0 hs1))

/-- Uniform polynomial decay for every fixed derivative of the Riesz transform. -/
theorem qLogRiesz_bound (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ D ξ, LineReady (K := K) δ D ξ → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) ((σ : ℂ) + I * t)‖ ≤
        A * D ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (4 * ((n + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    linarith only [hn]
  obtain ⟨c, hc, hl⟩ := qLFunction_strip_lower K p hδ hδ' hC hray hε hε1
  obtain ⟨U, η, hU, hη, hu⟩ := deriv_qLFunction_norm_small_power K hδ hδ' hε hε1
  let B := U * 3 ^ ε
  have hB : 0 < B := by unfold B; positivity
  let rad := min (min (1 / 4 : ℝ) (min δ η / 4)) (c / (2 * B))
  have hrad : 0 < rad := by unfold rad; positivity
  have hrad1 : rad ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hrad' : rad ≤ min δ η / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hBrad : B * rad ≤ c / 2 := by
    have h : rad ≤ c / (2 * B) := min_le_right _ _
    calc B * rad ≤ B * (c / (2 * B)) := mul_le_mul_of_nonneg_left h hB.le
      _ = c / 2 := by field_simp
  let A := (n.factorial : ℝ) * (32 * B / c) / rad ^ n
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, hA, ?_⟩
  intro D ξ h σ t hσ hσ2
  have hD := h.one_le
  have hDpos := zero_lt_one.trans_le hD
  let X := D * (|t| + 2)
  let P := X ^ ε
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hD (by linarith only [abs_nonneg t])
  have hX0 := zero_lt_one.trans_le hX1
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 hε.le
  have hlow : c * 1 / P ≤ ‖qLFunction ξ ((σ : ℂ) + I * t)‖ := by
    have h' := hl D ξ h σ t hσ hσ2
    change c * X ^ (-ε) ≤ _ at h'
    simpa only [P, mul_one, Real.rpow_neg hX0.le, div_eq_mul_inv] using h'
  have hbound : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      ‖deriv (qLFunction ξ) w‖ ≤ B * 1 * P := by
    intro w hw
    obtain ⟨hre, hnorm⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hrad' hw
    have hw_re : 1 - η ≤ w.re := by linarith only [hre, hη, min_le_right δ η]
    refine (hu ξ h.norm_le hD h.bound w hw_re).2.trans ?_
    have hbase : D * (‖w‖ + 2) ≤ 3 * X :=
      (mul_le_mul_of_nonneg_left hnorm hDpos.le).trans_eq (by unfold X; ring)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase hε.le)
      hU.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hX0.le, ← mul_assoc, mul_one]
  have han : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      AnalyticAt ℂ (qLFunction ξ) w := by
    intro w hw
    obtain ⟨hre, _⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hrad' hw
    exact qLFunction_analyticAt hδ hδ' hD h.bound (by linarith only [hre, hδ, min_le_left δ η])
  have hh := OAI.LargePrimeGaps.logRiesz_power_bound n hP1 zero_lt_one hc hB hrad hrad1 hBrad
    (by simpa using hσ) han hbound hlow
  have he_eq : ε * ((2 * n + 2 : ℕ) : ℝ) = 1 / 2 := by
    dsimp only [ε]; push_cast; field_simp; ring
  have hpow : P ^ (2 * n + 2) = X ^ (1 / 2 : ℝ) := by
    dsimp only [P]; rw [← Real.rpow_mul_natCast hX0.le, he_eq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hh
  change ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) ((σ : ℂ) + I * t)‖ ≤
    A * P ^ (2 * n + 2) / (|t| + 2) ^ 2 at hh
  rw [hpow] at hh
  refine hh.trans_eq ?_
  dsimp only [X]
  rw [Real.mul_rpow hDpos.le (by positivity), Real.rpow_neg (by positivity : 0 ≤ |t| + 2)]
  have ht : (|t| + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (3 / 2 : ℝ) = (|t| + 2) ^ 2 := by
    rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num]
    norm_num
  field_simp
  rw [← ht]

end CMGold
end

end
