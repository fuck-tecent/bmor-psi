import Mathlib
import Conjectures.TriangleLogSaving.Z01a

open MeasureTheory Finset
open scoped ComplexConjugate
namespace AbelZero
noncomputable section
/- The compact support argument and conjugation criterion follow the methods of
   TriangleLogSaving.D04eV2 and SD3 in the Goldbach proofs repository, Apache 2.0.
   We estimate the tail by backward induction, without a dyadic loss. -/
def r (y : ℝ) : ℂ := 1/2 + y * Complex.I
def m (y : ℝ) := analyticOrderNatAt riemannZeta (r y)

lemma ra (y : ℝ) : AnalyticAt ℂ riemannZeta (r y) := by
  apply analyticOn_riemannZeta
  intro h
  have hn := congrArg Complex.re h
  norm_num [r] at hn

lemma rn (y : ℝ) : r (-y) = conj (r y) := by simp [r, map_ofNat]

lemma mn (y : ℝ) : m (-y) = m y := by
  have e (n : ℕ) : conj ∘ iteratedDeriv n riemannZeta ∘ conj = iteratedDeriv n riemannZeta := by
    induction n with
    | zero => ext z; simp
    | succ n ih => rw [iteratedDeriv_succ, ← deriv_conj_conj, ih]
  have hc (n : ℕ) : iteratedDeriv n riemannZeta (conj (r y)) =
      conj (iteratedDeriv n riemannZeta (r y)) := by
    simpa only [Function.comp_apply, Complex.conj_conj] using (congrFun (e n) (conj (r y))).symm
  apply congrArg ENat.toNat
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ra _),
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ra _), rn]
  simp [hc]

lemma finiteZ (t : ℝ) : {y : ℝ | y ∈ Set.Ioc 0 t ∧ 0 < m y}.Finite := by
  have hc : Continuous r := by unfold r; fun_prop
  have S := (isCompact_Icc (a := 0) (b := t)).image hc
  apply (S.inter_riemannZetaZeros_finite.image Complex.im).subset
  rintro y ⟨⟨hy, ht⟩, hm⟩
  refine ⟨r y, ⟨⟨y, ⟨hy.le, ht⟩, rfl⟩, mem_riemannZetaZeros.mpr ?_⟩, by simp [r]⟩
  by_contra hn
  simp [m, analyticOrderNatAt, (ra y).analyticOrderAt_eq_zero.mpr hn] at hm

def Z (t : ℝ) : Finset ℝ := (finiteZ t).toFinset
lemma zmem {t y : ℝ} : y ∈ Z t ↔ y ∈ Set.Ioc 0 t ∧ 0 < m y := (finiteZ t).mem_toFinset

def F (x t : ℝ) : ℝ :=
  ∑ᶠ y : ℝ, if 0 < y ∧ y ≤ t then (∑ᶠ z : ℝ, if 0 < z ∧ z ≤ t then
    ((m y*m z:ℕ):ℝ)*4/(4+(y-z)^2)*Real.cos ((y-z)*Real.log x) else 0) else 0

lemma trunc (t : ℝ) (f : ℝ → ℝ) (hf : ∀ y, m y = 0 → f y = 0) :
    (∑ᶠ y, if 0 < y ∧ y ≤ t then f y else 0) = ∑ y ∈ Z t, f y := by
  rw [finsum_eq_sum_of_support_subset _ (s := Z t)]
  · exact sum_congr rfl fun y hy => ite_eq_left (zmem.mp hy).1
  intro y h
  rw [Function.mem_support] at h
  split at h
  · rename_i ht
    exact zmem.mpr ⟨ht, Nat.pos_of_ne_zero fun he => h (hf y he)⟩
  · contradiction

def ph (u y : ℝ) := Complex.exp (Complex.I * y * Real.log u)
def w (u y : ℝ) : ℂ := m y * (u : ℂ) ^ r y
def P (t u : ℝ) : ℂ := ∑ y ∈ Z t, w u y
def E (t u : ℝ) : ℂ := ∑ y ∈ Z t, (m y : ℂ) * ph u y

def W (y z : ℝ) : ℝ := (m y:ℝ)*m z * (4/(4+(y-z)^2))

lemma Frep (x t : ℝ) :
    F x t = ∑ y ∈ Z t, ∑ z ∈ Z t, W y z * Real.cos ((y-z)*Real.log x) := by
  unfold F
  rw [trunc t _ (by intro y h; simp [h])]
  refine sum_congr rfl fun y _ => ?_
  rw [trunc t _ (by intro z h; simp [h])]
  refine sum_congr rfl fun z _ => ?_
  simp only [W, Nat.cast_mul]
  ring

lemma small {t T : ℝ} (ht : t ≤ T) (x : ℝ) :
    F x t ≤ (∑ y ∈ Z T, (m y : ℝ))^2 := by
  rw [Frep]
  have hz : Z t ⊆ Z T := by
    intro y hy
    obtain ⟨⟨h, h'⟩, h''⟩ := zmem.mp hy
    exact zmem.mpr ⟨⟨h, h'.trans ht⟩, h''⟩
  calc
    _ ≤ ∑ y ∈ Z t, ∑ z ∈ Z t, (m y : ℝ) * m z := by
      refine sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
      have hw : 4/(4+(y-z)^2) ≤ 1 := by
        apply (div_le_one (by positivity)).mpr
        linarith [sq_nonneg (y-z)]
      unfold W
      exact (mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)).trans
        (mul_le_of_le_one_right (by positivity) hw)
    _ = (∑ y ∈ Z t, (m y : ℝ))^2 := by rw [sq, sum_mul]; simp_rw [mul_sum]
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (sum_le_sum_of_subset_of_nonneg hz (by intros; positivity)) _

lemma reW (x y z : ℝ) :
    ((m y:ℂ) * conj (m z:ℂ) * ph x (y-z) * ((4/(4+(y-z)^2):ℝ):ℂ)).re =
    W y z * Real.cos ((y-z)*Real.log x) := by
  rw [map_natCast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  simp [W,ph,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  ring

lemma zsum {A : Type} [AddCommMonoid A] (t : ℝ) (f : ℝ → A) :
    (∑ i : Fin (Z t).card, f ((Z t).equivFin.symm i)) = ∑ y ∈ Z t, f y :=
  ((Z t).equivFin.symm.sum_comp (fun i => f i.val)).trans (sum_attach _ _)

lemma energy {Y : ℝ} (hY : 0 < Y) (t : ℝ) :
    (∫ u in Y..2*Y, ‖E t u‖^2/u) ≤ 4*F Y t := by
  let γ := fun i : Fin (Z t).card => ((Z t).equivFin.symm i).val
  have h := Conjectures.TriangleLogSaving.Z01a _ γ (fun i => (m (γ i) : ℂ)) Y hY
  have e (u : ℝ) : (∑ j, (m (γ j) : ℂ) * ph u (γ j)) = E t u :=
    zsum t (fun y => (m y : ℂ)*ph u y)
  have k (y : ℝ) : (∑ j, ((m y:ℂ) * conj (m (γ j):ℂ) * ph Y (y-γ j) *
      ((4/(4+(y-γ j)^2):ℝ):ℂ)).re) =
      ∑ z ∈ Z t, W y z * Real.cos ((y-z)*Real.log Y) := by
    simp_rw [reW]
    exact zsum t (fun z => W y z * Real.cos ((y-z)*Real.log Y))
  change (∫ u in Y..2*Y, ‖∑ j, (m (γ j) : ℂ) * ph u (γ j)‖^2/u) ≤
    4 * ∑ i, ∑ j, ((m (γ i):ℂ) * conj (m (γ j):ℂ) * ph Y (γ i-γ j) *
      ((4/(4+(γ i-γ j)^2):ℝ):ℂ)).re at h
  simp_rw [e, k] at h
  rw [Frep]
  exact h.trans_eq (congrArg (4 * ·) (zsum t (fun y => ∑ z ∈ Z t,
    W y z * Real.cos ((y-z)*Real.log Y))))

lemma cw (y : ℝ) : Continuous (fun u => w u y) := by
  rw [continuous_iff_continuousAt]
  exact fun x => continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const
    x (r y) (.inl (by norm_num [r])))

lemma cp (t : ℝ) : Continuous (P t) := continuous_finsetSum _ fun y _ => cw y

lemma prep (t : ℝ) {u : ℝ} (hu : 0 < u) :
    P t u = (Real.sqrt u:ℂ) * E t u := by
  unfold E P
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hn : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hw : (u : ℂ) ^ r y = (Real.sqrt u:ℂ) * ph u y := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hu.le, Complex.cpow_def_of_ne_zero hn,
      Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log hu.le, ph, ← Complex.exp_add]
    congr 1
    simp only [r, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  unfold w
  rw [hw]
  ring

lemma mean {Y : ℝ} (hY : 0 < Y) (t : ℝ) :
    (∫ u in Set.Icc Y (2*Y), ‖P t u‖^2) ≤ (2*Y)^2 * (4*F Y t) := by
  have he := energy hY t
  rw [intervalIntegral.integral_of_le (by linarith : Y ≤ 2*Y), ← integral_Icc_eq_integral_Ioc] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left he (sq_nonneg (2*Y)))
  rw [← integral_const_mul]
  have hd (u : ℝ) (hu : u ∈ Set.Icc Y (2*Y)) : 0 < u := hY.trans_le hu.1
  have ec : ContinuousOn (E t) (Set.Icc Y (2*Y)) := by
    have hl : ContinuousOn Real.log (Set.Icc Y (2*Y)) :=
      continuousOn_id.log fun x hx => (hd x hx).ne'
    refine continuousOn_finsetSum _ fun y _ => ?_
    exact continuousOn_const.mul (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn hl)).cexp
  have ic : ContinuousOn (fun u => (2*Y)^2 * (‖E t u‖^2/u)) (Set.Icc Y (2*Y)) :=
    continuousOn_const.mul ((ec.norm.pow 2).div continuousOn_id (fun u hu => (hd u hu).ne'))
  apply setIntegral_mono_on ((cp t).norm.pow 2).continuousOn.integrableOn_Icc
    ic.integrableOn_Icc measurableSet_Icc
  intro u hu
  have hp := hd u hu
  change ‖P t u‖^2 ≤ _
  rw [prep _ hp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hp.le, ← mul_div_assoc]
  apply (le_div_iff₀ hp).mpr
  rw [mul_right_comm, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hu.2 2) (sq_nonneg _)

abbrev L (Y : ℝ) (f : ℝ → ℂ) := lpNorm f 2 (volume.restrict (Set.Icc Y (2*Y)))

lemma ltwo (Y : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    L Y f = Real.sqrt (∫ x in Set.Icc Y (2*Y), ‖f x‖^2) := by
  rw [L, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable, Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two]

lemma mem (Y : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Set.Icc Y (2*Y))) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    (hf.norm.pow 2).continuousOn.integrableOn_Icc

lemma lower {t : ℝ} (ht : 0 < t) : t ≤ ‖r t‖ := by
  simpa [r, abs_of_pos ht] using Complex.abs_im_le_norm (r t)

def v (t : ℝ) := (r t)⁻¹

lemma factor {t : ℝ} (ht : 0 < t) : ‖v t‖ * √t ≤ 1/√t := by
  rw [v, norm_inv, inv_mul_eq_div]
  have hn := ht.trans_le (lower ht)
  rw [div_le_div_iff₀ hn (by positivity), one_mul, Real.mul_self_sqrt ht.le]
  exact lower ht

lemma jump {t s : ℝ} (ht : 0 < t) (h : t < s) :
    ‖v t - v s‖ * √t ≤ 2 * (1 / √t - 1 / √s) := by
  have hs := ht.trans h
  have nt := norm_pos_iff.mp (ht.trans_le (lower ht))
  have ns := norm_pos_iff.mp (hs.trans_le (lower hs))
  have e : r s - r t = ((s-t:ℝ):ℂ)*Complex.I := by unfold r; push_cast; ring
  have hv : v t - v s = (r s-r t)/(r t*r s) := by unfold v; field_simp
  rw [hv, e, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr h), norm_mul]
  calc
    _ ≤ (s-t)/(t*s)*√t := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (sub_nonneg.mpr h.le) (by positivity)
        (mul_le_mul (lower ht) (lower hs) hs.le (norm_nonneg _))) (by positivity)
    _ = (√s+√t)/√s * (1 / √t - 1 / √s) := by
      have gt : 0 < √t := by positivity
      have gs : 0 < √s := by positivity
      have h1 := Real.sq_sqrt ht.le
      have h2 := Real.sq_sqrt hs.le
      field_simp
      ring_nf
      simp only [h1, h2]
      ring
    _ ≤ _ := by
      have gs : 0 < √s := by positivity
      have g := Real.sqrt_le_sqrt h.le
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ gs).mpr (by linarith))
        (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) g))

def R (t U : ℝ) := (Z U).filter (fun y => t < y)
def D (t U u : ℝ) := ∑ y ∈ R t U, v y * w u y
lemma cd (t U : ℝ) : Continuous (D t U) :=
  continuous_finsetSum _ fun y _ => continuous_const.mul (cw y)

lemma step {t U s : ℝ} (hs : s ∈ R t U) (hl : ∀ y ∈ R t U, s ≤ y) :
    R s U ⊂ R t U ∧
    D t U + v t • P t = (D s U + v s • P s) + (v t - v s) • P t := by
  obtain ⟨hZ, hts⟩ := mem_filter.mp hs
  have hsu := (zmem.mp hZ).1.2
  have hR : R s U = (R t U).erase s := by
    ext y
    rw [mem_erase, R, mem_filter]
    constructor
    · exact fun h => ⟨h.2.ne', mem_filter.mpr ⟨h.1, hts.trans h.2⟩⟩
    · exact fun h => ⟨(mem_filter.mp h.2).1, lt_of_le_of_ne (hl _ h.2) h.1.symm⟩
  have hP : Z s = insert s (Z t) := by
    ext y
    rw [mem_insert, zmem, zmem]
    constructor
    · rintro ⟨⟨hy, hys⟩, hm⟩
      by_cases h : y ≤ t
      · exact .inr ⟨⟨hy, h⟩, hm⟩
      exact .inl (le_antisymm hys (hl y (mem_filter.mpr
        ⟨zmem.mpr ⟨⟨hy, hys.trans hsu⟩, hm⟩, lt_of_not_ge h⟩)))
    · rintro (rfl | ⟨⟨hy, hyt⟩, hm⟩)
      · exact ⟨⟨(zmem.mp hZ).1.1, le_rfl⟩, (zmem.mp hZ).2⟩
      · exact ⟨⟨hy, hyt.trans hts.le⟩, hm⟩
  refine ⟨hR ▸ ?_, ?_⟩
  · exact erase_ssubset hs
  · funext u
    have hn : s ∉ Z t := fun h => hts.not_ge (zmem.mp h).1.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, D, P, hP, sum_insert hn, hR]
    rw [← add_sum_erase _ (fun y => v y * w u y) hs]
    ring

lemma abel {Y a U B : ℝ} (ha : 0 < a) (hau : a ≤ U) (hB : 0 ≤ B)
    (hP : ∀ t, a ≤ t → t ≤ U → L Y (P t) ≤ B * √t) :
    L Y (D a U) ≤ 3*B / √a := by
  have first (t) (ht : a ≤ t) (hu : t ≤ U) : L Y (v t • P t) ≤ B/√t := by
    rw [L, lpNorm_const_smul, coe_nnNorm]
    calc
      _ ≤ ‖v t‖ * (B * √t) := mul_le_mul_of_nonneg_left (hP t ht hu) (norm_nonneg _)
      _ = B * (‖v t‖ * √t) := by ring
      _ ≤ B * (1 / √t) := mul_le_mul_of_nonneg_left (factor (ha.trans_le ht)) hB
      _ = _ := by ring
  have aux (S : Finset ℝ) (t : ℝ) (ht : a ≤ t) (hu : t ≤ U) (he : R t U = S) :
      L Y (D t U + v t • P t) ≤ 2*B/√t := by
    induction S using Finset.strongInductionOn generalizing t with
    | _ S ih =>
      subst S
      by_cases h : (R t U).Nonempty
      · let s := (R t U).min' h
        have hs : s ∈ R t U := min'_mem _ h
        obtain ⟨hss, heq⟩ := step hs (fun _ hy => min'_le _ _ hy)
        obtain ⟨hz, hts⟩ := mem_filter.mp hs
        have hi := ih _ hss s (ht.trans hts.le) (zmem.mp hz).1.2 rfl
        rw [heq]
        apply le_trans (lpNorm_add_le (mem Y ((cd s U).add
          (continuous_const.smul (cp s)))) (by norm_num))
        have hj := mul_le_mul_of_nonneg_left (jump (ha.trans_le ht) hts) hB
        rw [lpNorm_const_smul, coe_nnNorm]
        apply le_trans (add_le_add hi (mul_le_mul_of_nonneg_left (hP t ht hu) (norm_nonneg _)))
        simp only [div_eq_mul_inv] at hj ⊢
        linarith only [hj]
      · have hz : D t U = 0 := by funext u; simp [D,not_nonempty_iff_eq_empty.mp h]
        rw [hz, zero_add]
        exact (first t ht hu).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hl := aux _ a le_rfl hau rfl
  have hc : Continuous (D a U + v a • P a) := (cd a U).add (continuous_const.smul (cp a))
  have h := lpNorm_sub_le (g := v a • P a) (mem Y hc) (by norm_num)
  rw [add_sub_cancel_right] at h
  exact h.trans ((add_le_add hl (first a le_rfl hau)).trans_eq (by ring))

def Bnd (K X : ℝ) := 8 * X * √(K*Real.log (2*X))

lemma prefixBound {X Y K t : ℝ} (hX : 2 ≤ X) (hy : X ≤ Y) (hy' : Y ≤ 2*X)
    (hk : 0 < K) (ht : 1 ≤ t) (hf : F Y t ≤ K*t*Real.log (2*X)) :
    L Y (P t) ≤ Bnd K X * √t := by
  have hx : 0 < X := by linarith
  have hl := Real.log_pos (by linarith : 1 < 2*X)
  have ht' : 0 < t := by linarith
  have hy0 := hx.trans_le hy
  rw [ltwo Y (cp t), Real.sqrt_le_iff, Bnd]
  refine ⟨by positivity, (mean hy0 t).trans ?_⟩
  calc
    _ ≤ (2*Y)^2 * (4*(K*t*Real.log (2*X))) := by gcongr
    _ ≤ (2*(2*X))^2 * (4*(K*t*Real.log (2*X))) := by gcongr
    _ = _ := by
      rw [mul_pow (8 * X * _), mul_pow (8 * X), Real.sq_sqrt ht'.le,
        Real.sq_sqrt (mul_nonneg hk.le hl.le)]
      ring

def guardF := ∃ A x₀ : ℝ, 0 < A ∧ 2 ≤ x₀ ∧ ∀ x U : ℝ, x₀ ≤ x →
  2 ≤ U → U ≤ x^2 → F x U ≤ A*U*Real.log x

lemma bound (h : guardF) :
    ∃ K : ℝ, 0 < K ∧ ∀ X Y t : ℝ, 2 ≤ X → X ≤ Y → Y ≤ 2*X → 1 ≤ t → t ≤ X^2 →
      L Y (P t) ≤ Bnd K X * √t := by
  obtain ⟨A, x₀, hA, hx₀, hf⟩ := h
  let M := (∑ y ∈ Z (x₀^2), (m y : ℝ))^2
  have hm : 0 ≤ M := sq_nonneg _
  have hk : 0 < A + M := by positivity
  refine ⟨A + M, hk, ?_⟩
  intro X Y t hx hy hy' ht ht'
  apply prefixBound hx hy hy' hk ht
  have hx' : 0 < X := by linarith
  have hl : 1 ≤ Real.log (2*X) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith [Real.exp_one_lt_d9])
  by_cases ht0 : t ≤ x₀^2
  · exact (small ht0 Y).trans (show M ≤ _ from
      (show M ≤ A+M by linarith).trans ((le_mul_of_one_le_right hk.le ht).trans
        (le_mul_of_one_le_right (mul_nonneg hk.le (by linarith)) hl)))
  have h0 : x₀ ≤ Y := by
    by_contra! hn
    exact ht0 (ht'.trans (pow_le_pow_left₀ hx'.le (hy.trans hn.le) 2))
  have h2 : 2 ≤ t := by nlinarith
  apply (hf Y t h0 h2 (ht'.trans (pow_le_pow_left₀ hx'.le hy 2))).trans
  have hy1 := Real.log_pos (show 1 < Y by linarith)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    (Real.log_le_log (by linarith) hy') hy1.le (by positivity)

def both (a U : ℝ) := R a U ∪ (R a U).image Neg.neg
lemma pos {a U y : ℝ} (h : y ∈ R a U) : 0 < y := (zmem.mp (mem_filter.mp h).1).1.1

lemma table {a U : ℝ} (ha : 0 < a) (y : ℝ) :
    y ∈ both a U ↔ (a < |y| ∧ |y| ≤ U) ∧ 0 < m y := by
  rw [both, mem_union, mem_image]
  constructor
  · rintro (hy | ⟨z, hz, rfl⟩)
    · rw [abs_of_pos (pos hy)]
      obtain ⟨hs, ht⟩ := mem_filter.mp hy
      exact ⟨⟨ht, (zmem.mp hs).1.2⟩, (zmem.mp hs).2⟩
    · rw [abs_neg, abs_of_pos (pos hz), mn]
      obtain ⟨hs, ht⟩ := mem_filter.mp hz
      exact ⟨⟨ht, (zmem.mp hs).1.2⟩, (zmem.mp hs).2⟩
  rintro ⟨⟨ht, hu⟩, hm⟩
  rcases le_total 0 y with hp|hp
  · rw [abs_of_nonneg hp] at ht hu
    exact .inl (mem_filter.mpr ⟨zmem.mpr ⟨⟨ha.trans ht, hu⟩,hm⟩,ht⟩)
  rw [abs_of_nonpos hp] at ht hu
  exact .inr ⟨-y, mem_filter.mpr ⟨zmem.mpr ⟨⟨ha.trans ht,hu⟩,by rwa [mn]⟩,ht⟩,neg_neg y⟩

def J (a U u : ℝ) := ∑ y ∈ both a U, v y * w u y
lemma cj (a U : ℝ) : Continuous (J a U) :=
  continuous_finsetSum _ fun y _ => continuous_const.mul (cw y)

lemma symmJ (a U : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖J a U u‖ ≤ 2*‖D a U u‖ := by
  have hd : Disjoint (R a U) ((R a U).image Neg.neg) := by
    rw [disjoint_left]
    intro y hy hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    exact (neg_neg_of_pos (pos hz)).not_ge (pos hy).le
  have he : J a U u = D a U u + conj (D a U u) := by
    rw [J, both, sum_union hd, sum_image (neg_injective.injOn), D, map_sum]
    refine congrArg ((∑ y ∈ R a U, v y * w u y) + ·) ?_
    refine sum_congr rfl fun y _ => ?_
    have arg : (u:ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hu.le]
      exact Real.pi_pos.ne
    rw [w, w, v, v, mn, rn, Complex.cpow_conj _ _ arg, Complex.conj_ofReal]
    simp only [map_mul, map_inv₀, map_natCast]
  rw [he, two_mul]
  exact (norm_add_le _ _).trans_eq (by rw [Complex.norm_conj])

def G (a U H : ℝ) (u : ℝ) := ∑ y ∈ both a U,
  (m y:ℂ)*(((u+H:ℝ):ℂ)^(r y)-(u:ℂ)^(r y))/r y

lemma gsub (a U H u : ℝ) : G a U H u = J a U (u+H) - J a U u := by
  rw [J, J, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  unfold w v
  ring

lemma cg (a U H : ℝ) : Continuous (G a U H) := by
  simp_rw [show G a U H = fun u => J a U (u+H) - J a U u from funext (gsub _ _ _)]
  exact ((cj a U).comp (continuous_id.add continuous_const)).sub (cj a U)

lemma pg (a U H u : ℝ) (hu : 0 < u) (hh : 0 < H) :
    ‖G a U H u‖^2 ≤ 8 * (‖D a U (u+H)‖^2 + ‖D a U u‖^2) := by
  rw [gsub]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add (symmJ a U (add_pos hu hh)) (symmJ a U hu))) 2)
  nlinarith [sq_nonneg (‖D a U (u+H)‖ - ‖D a U u‖)]

lemma combine {X H a U M : ℝ} (hx : 2 ≤ X) (hh : 1 ≤ H) (hhx : H ≤ X)
    (h : ∀ Y : ℝ, X ≤ Y → Y ≤ 2*X →
      (∫ u in Y..2*Y, ‖D a U u‖^2) ≤ M) :
    (∫ u in Set.Icc X (2*X), ‖G a U H u‖^2) ≤ 24*M := by
  let q (u : ℝ) := ‖D a U u‖^2
  have hq : Continuous q := (cd _ _).norm.pow 2
  have hq' : Continuous (fun u => q (u+H)) := hq.comp (continuous_id.add continuous_const)
  have hb : X ≤ 2*X := by linarith
  have ht : (∫ u in X..2*X, q (u+H)) ≤ M + M := by
    rw [intervalIntegral.integral_comp_add_right q H]
    apply le_trans (intervalIntegral.integral_mono_interval (show X ≤ X+H by linarith)
      (by linarith) (show 2*X+H ≤ 2*(2*X) by linarith)
      (Filter.Eventually.of_forall fun u => sq_nonneg _) (hq.intervalIntegrable _ _))
    rw [← intervalIntegral.integral_add_adjacent_intervals (hq.intervalIntegrable X (2*X))
      (hq.intervalIntegrable _ _)]
    exact add_le_add (h X le_rfl hb) (h (2*X) hb le_rfl)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb]
  have hc : Continuous (fun u => 8 * (q (u+H) + q u)) :=
    continuous_const.mul (hq'.add hq)
  apply le_trans (intervalIntegral.integral_mono_on hb
    (((cg a U H).norm.pow 2).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    (fun u hu => pg a U H u (by linarith [hu.1]) (by linarith)))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (hq'.intervalIntegrable _ _) (hq.intervalIntegrable _ _)]
  have hs : (∫ u in X..2*X, q u) ≤ M := h X le_rfl hb
  linarith only [ht, hs]

lemma finish {X H K : ℝ} (hx : 2 ≤ X) (hh : 1 ≤ H) (hhx : H ≤ X) (hk : 0 < K)
    (hp : ∀ Y t : ℝ, X ≤ Y → Y ≤ 2*X → 1 ≤ t → t ≤ X^2 →
      L Y (P t) ≤ Bnd K X * √t) :
    (∫ u in Set.Icc X (2*X), ‖G (X/H) (X^2) H u‖^2) ≤
      13824*K*H*X*Real.log (2*X) := by
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  have ha : 1 ≤ X/H := (one_le_div hh0).mpr hhx
  have ha0 : 0 < X/H := by positivity
  have hu : X/H ≤ X^2 := (div_le_self hx0.le hh).trans (by nlinarith)
  have hl := Real.log_pos (show 1 < 2*X by linarith)
  apply le_trans (combine (M := (3 * Bnd K X / √(X/H))^2) hx hh hhx ?_)
  · rw [div_pow, Real.sq_sqrt ha0.le, Bnd, mul_pow, mul_pow (8*X),
      Real.sq_sqrt (mul_nonneg hk.le hl.le)]
    field_simp
    <;> exact le_of_eq (by ring)
  intro Y hy hy'
  have hb : 0 ≤ Bnd K X := by unfold Bnd; positivity
  have hl' := abel (Y := Y) ha0 hu hb (fun t ht htu => hp Y t hy hy' (ha.trans ht) htu)
  rw [ltwo _ (cd _ _)] at hl'
  rw [intervalIntegral.integral_of_le (by linarith : Y ≤ 2*Y), ← integral_Icc_eq_integral_Ioc]
  exact (Real.sqrt_le_iff.mp hl').2
end
end AbelZero

theorem Conjectures.TriangleLogSaving.Z01eV2 : (RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
let F : ℝ → ℝ → ℝ := fun x T =>
 ∑ᶠ y : ℝ, if 0 < y ∧ y ≤ T then
  (∑ᶠ z : ℝ, if 0 < z ∧ z ≤ T then
   ((mult y*mult z:ℕ):ℝ)*4/(4+(y-z)^2)*Real.cos ((y-z)*Real.log x) else 0)
 else 0
(∀ T : ℝ, 0 ≤ T → ∃ Γ : Finset ℝ, full (Set.Ioc 0 T) Γ) ∧
((∃ A x₀ : ℝ, 0 < A ∧ 2 ≤ x₀ ∧ ∀ x U : ℝ, x₀ ≤ x →
 2 ≤ U → U ≤ x^2 → F x U ≤ A*U*Real.log x) →
∃ C : ℝ, 0 < C ∧ ∀ X H : ℝ, 2 ≤ X → 1 ≤ H → H ≤ X →
∃ Γ : Finset ℝ, full {y | X/H < |y| ∧ |y| ≤ X^2} Γ ∧
let g : ℝ → ℂ := fun u => ∑ y ∈ Γ, (mult y:ℂ)*(((u+H:ℝ):ℂ)^(ρ y)-(u:ℂ)^(ρ y))/ρ y
MeasureTheory.IntegrableOn (fun u => ‖g u‖^2) (Set.Icc X (2*X)) ∧
(∫ u in Set.Icc X (2*X), ‖g u‖^2) ≤ C*H*X*Real.log (2*X))) := by
  intro _ ρ mult full corr
  refine ⟨fun T _ => ⟨AbelZero.Z T, fun _ => AbelZero.zmem⟩, ?_⟩
  intro h
  obtain ⟨K, hk, hp⟩ := AbelZero.bound h
  refine ⟨13824*K, by positivity, ?_⟩
  intro X H hx hh hhx
  have ha : 0 < X/H := div_pos (by linarith) (by linarith)
  refine ⟨AbelZero.both (X/H) (X^2), AbelZero.table ha, ?_⟩
  exact ⟨((AbelZero.cg (X/H) (X^2) H).norm.pow 2).continuousOn.integrableOn_Icc,
    AbelZero.finish hx hh hhx hk (fun Y t => hp X Y t hx)⟩
