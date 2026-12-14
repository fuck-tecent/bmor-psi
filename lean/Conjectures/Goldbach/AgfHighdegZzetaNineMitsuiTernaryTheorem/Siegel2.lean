import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SiegelResidue
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SWDefs
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.FiniteChars
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Units
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Arithmetic
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.HeckeAnalytic
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Siegel1

/- Adapted from zc635, QGold5Siegel2, Apache-2.0.
Quadratic characters are evaluated on ideals and the analytic radius depends on the field. -/
open NumberField Complex Real MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace CMGoldNine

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

private lemma exp_single (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p ^ 2} ℚ K]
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

private lemma exp_prod (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p ^ 2} ℚ K]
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

private def Comparison (p : ℕ) [Fact p.Prime] (r : RealRay K) (β τ η A W : ℝ) : Prop :=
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
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p ^ 2} ℚ K]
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
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p ^ 2} ℚ K]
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
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p ^ 2} ℚ K]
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

end CMGoldNine
end
