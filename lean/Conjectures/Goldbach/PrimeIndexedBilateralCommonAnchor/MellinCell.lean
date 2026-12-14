import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.PrimeTransform
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.MellinEnergy

open MeasureTheory

namespace BilateralAnchor.Mellin

theorem wave_norm (t y : ℝ) : ‖phase t y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem main_derivative (t y : ℝ) (hy : 0 < y) (hg : 1 ≤ Real.log y) :
    HasDerivAt (fun x => phase t x / (Real.log x : ℂ))
      (((t : ℂ) * Complex.I) * ((y : ℂ)⁻¹ * (phase t y / (Real.log y : ℂ))) -
        ((y : ℂ)⁻¹ * (phase t y / (Real.log y : ℂ))) / (Real.log y : ℂ)) y := by
  have hg' : (Real.log y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith)
  have h := (Real.hasDerivAt_log hy.ne')
  have h' := (((h.const_mul t).ofReal_comp.mul_const Complex.I).cexp).fun_div
    h.ofReal_comp hg'
  convert h' using 1 <;> first | rfl | (unfold phase; push_cast; field_simp)

/-- The integral for the principal character has an integrable square in the
twist parameter, uniformly in the endpoints apart from logarithmic loss. -/
theorem integralModel_decay {l u : ℝ} (t : ℝ) (hl : 0 < l) (hg : 1 ≤ Real.log l)
    (hu : l ≤ u) :
    ‖integralModel 1 t l u‖ ≤ (2 + 2 * Real.log u) / (1 + |t|) := by
  let F (y : ℝ) := phase t y / (Real.log y : ℂ)
  let G (y : ℝ) := (y : ℂ)⁻¹ * F y
  let E (y : ℝ) := G y / (Real.log y : ℂ)
  have he : integralModel 1 t l u = ∫ y in Set.Ioc l u, G y := by
    simp only [integralModel, G, F, weight, Real.rpow_neg_one, Complex.ofReal_inv]
  have hp (y : ℝ) (hy : y ∈ Set.Icc l u) : 0 < y := hl.trans_le hy.1
  have hlog (y : ℝ) (hy : y ∈ Set.Icc l u) : 1 ≤ Real.log y :=
    hg.trans (Real.log_le_log hl hy.1)
  have hne (y : ℝ) (hy : y ∈ Set.Icc l u) : (Real.log y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [hlog y hy])
  have hf (y : ℝ) (hy : y ∈ Set.Icc l u) : ‖F y‖ ≤ 1 := by
    unfold F
    rw [norm_div, wave_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le zero_lt_one (hlog y hy))]
    exact div_le_self zero_le_one (hlog y hy)
  have hG (y : ℝ) (hy : y ∈ Set.Icc l u) : ‖G y‖ ≤ y⁻¹ := by
    unfold G
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp y hy)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (hp y hy).le) (hf y hy)
  have hE (y : ℝ) (hy : y ∈ Set.Icc l u) : ‖E y‖ ≤ y⁻¹ := by
    unfold E
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le zero_lt_one (hlog y hy))]
    exact (div_le_self (norm_nonneg _) (hlog y hy)).trans (hG y hy)
  have hbd (H : ℝ → ℂ) (hH : ∀ y ∈ Set.Icc l u, ‖H y‖ ≤ y⁻¹) :
      ‖∫ y in Set.Ioc l u, H y‖ ≤ Real.log u := by
    have hi : ContinuousOn (fun y : ℝ => y⁻¹) (Set.Icc l u) :=
      continuousOn_id.inv₀ fun y hy => (hp y hy).ne'
    refine (norm_integral_le_of_norm_le (hi.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hH y (Set.Ioc_subset_Icc_self hy)
    · rw [← intervalIntegral.integral_of_le hu, integral_inv_of_pos hl (hl.trans_le hu),
        Real.log_div (hl.trans_le hu).ne' hl.ne']
      linarith
  have hc (y : ℝ) (hy : y ∈ Set.Icc l u) :
      HasDerivAt F (((t : ℂ) * Complex.I) * G y - E y) y :=
    main_derivative t y (hp y hy) (hlog y hy)
  have cf : ContinuousOn F (Set.Icc l u) := fun y hy =>
    (hc y hy).continuousAt.continuousWithinAt
  have cg : ContinuousOn G (Set.Icc l u) := by
    apply ContinuousOn.mul _ cf
    exact Complex.continuous_ofReal.continuousOn.inv₀ fun y hy =>
      Complex.ofReal_ne_zero.mpr (hp y hy).ne'
  have ce : ContinuousOn E (Set.Icc l u) :=
    cg.div (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun y hy => (hp y hy).ne')) hne
  have heq : (t : ℂ) * Complex.I * (∫ y in Set.Ioc l u, G y) =
      F u - F l + (∫ y in Set.Ioc l u, E y) := by
    have hd : ContinuousOn (fun y => (t : ℂ) * Complex.I * G y - E y) (Set.Icc l u) :=
      (continuousOn_const.mul cg).sub ce
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F) (f' := fun y => (t : ℂ) * Complex.I * G y - E y) (a := l) (b := u)
      (by rw [Set.uIcc_of_le hu]; exact hc)
      (by apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hu])
    rw [intervalIntegral.integral_of_le hu, integral_sub
      (f := fun y => (t : ℂ) * Complex.I * G y)
      ((cg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _)
      (ce.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self), integral_const_mul] at hi
    exact sub_eq_iff_eq_add.mp hi
  have ht := (congrArg norm heq).trans_le (norm_add_le _ _)
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at ht
  have ha : ‖F u - F l‖ ≤ 1 + 1 :=
    norm_sub_le_of_le (hf u ⟨hu, le_rfl⟩) (hf l ⟨le_rfl, hu⟩)
  rw [he, le_div_iff₀ (by positivity)]
  linarith [hbd G hG, hbd E hE]

end BilateralAnchor.Mellin

namespace BilateralAnchor.Mellin

noncomputable def bucket (δ y : ℝ) : ℕ := ⌈Real.log y / δ⌉₊

theorem bucket_gap {δ y : ℝ} (hd : 0 < δ) (hy : 1 ≤ y) :
    0 ≤ δ * bucket δ y - Real.log y ∧ δ * bucket δ y - Real.log y ≤ δ := by
  have h₁ : Real.log y / δ ≤ (bucket δ y : ℝ) := Nat.le_ceil _
  have h₂ : (bucket δ y : ℝ) < Real.log y / δ + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hy) hd.le)
  constructor
  · linarith [(div_le_iff₀ hd).mp h₁]
  · linarith [(lt_div_iff₀ hd).mp (sub_lt_iff_lt_add.mpr h₂ : (bucket δ y : ℝ) - 1 <
        Real.log y / δ)]

private theorem perturb {β ξ e : ℝ} (hb : 0 ≤ β) (he : 0 ≤ e) :
    ‖(Real.exp (-β * e) : ℂ) * Complex.exp (((ξ * e : ℝ) : ℂ) * Complex.I) - 1‖ ≤
      (β + |ξ|) * e := by
  let z := Complex.exp (((ξ * e : ℝ) : ℂ) * Complex.I)
  let a := Real.exp (-β * e)
  have ha : a ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) he)
  have hc : ‖(a : ℂ) * z - z‖ ≤ β * e := by
    rw [← sub_one_mul, norm_mul, show ‖z‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
      mul_one, show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by simp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ha)]
    unfold a
    linarith [Real.add_one_le_exp (-β * e)]
  have hz : ‖z - 1‖ ≤ |ξ| * e := by
    unfold z
    rw [mul_comm _ Complex.I]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := ξ * e)).trans_eq ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg he]
  rw [add_mul]
  exact (show ‖(a : ℂ) * z - 1‖ ≤ ‖(a : ℂ) * z - z‖ + ‖z - 1‖ from
    by simpa only [dist_eq_norm] using dist_triangle ((a : ℂ) * z) z 1).trans (add_le_add hc hz)

variable {K : ℕ} [NeZero K]

theorem char_twist {δ ω : ℝ} (hw : ω * δ = 2 * Real.pi / K)
    (j : ℕ) (k : ZMod K) :
    ZMod.stdAddChar ((j : ZMod K) * k) =
      Complex.exp (((ω * (k.valMinAbs : ℝ) * (δ * j) : ℝ) : ℂ) * Complex.I) := by
  have he : (j : ZMod K) * k = (((j : ℤ) * k.valMinAbs : ℤ) : ZMod K) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.coe_valMinAbs]
  rw [he, ZMod.stdAddChar_coe,
    show ω * (k.valMinAbs : ℝ) * (δ * j) = ω * δ * k.valMinAbs * j by ring, hw]
  congr 1
  push_cast
  ring

theorem bucket_twist {δ ω β y : ℝ} (hd : 0 < δ) (ho : 0 ≤ ω)
    (hw : ω * δ = 2 * Real.pi / K) (hb : 0 ≤ β) (hy : 1 ≤ y)
    (t : ℝ) (k : ZMod K) :
    ‖(Real.exp (-(β * δ) * bucket δ y) : ℂ) * phase t y *
        ZMod.stdAddChar ((bucket δ y : ZMod K) * k) -
      (weight β y : ℂ) * phase (t + ω * (k.valMinAbs : ℝ)) y‖ ≤
      (β + ω * |(k.valMinAbs : ℝ)|) * δ := by
  let ξ := ω * (k.valMinAbs : ℝ)
  let e := δ * bucket δ y - Real.log y
  have he := bucket_gap hd hy
  have hh : (Real.exp (-(β * δ) * bucket δ y) : ℂ) * phase t y *
      ZMod.stdAddChar ((bucket δ y : ZMod K) * k) =
      (weight β y : ℂ) * phase (t + ξ) y *
        ((Real.exp (-β * e) : ℂ) * Complex.exp (((ξ * e : ℝ) : ℂ) * Complex.I)) := by
    rw [char_twist hw, weight, Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hy)]
    unfold phase ξ e
    simp only [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hn : ‖(weight β y : ℂ) * phase (t + ξ) y‖ ≤ 1 := by
    rw [norm_mul, wave_norm, mul_one, weight, Real.rpow_def_of_pos
      (lt_of_lt_of_le zero_lt_one hy), Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (Real.log_nonneg hy) (neg_nonpos.mpr hb))
  rw [hh]
  change ‖(weight β y : ℂ) * phase (t + ξ) y * _ -
    (weight β y : ℂ) * phase (t + ξ) y‖ ≤ _
  rw [← mul_sub_one, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hn).trans
    ((perturb hb he.1).trans ?_)
  unfold ξ
  rw [abs_mul, abs_of_nonneg ho]
  exact mul_le_mul_of_nonneg_left he.2 (by positivity)

end BilateralAnchor.Mellin

open Finset

namespace BilateralAnchor.Mellin

variable {K : ℕ} [NeZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A mass function of sums of independent indices, over all the labelled factors. -/
noncomputable def bundle (f : ι → ZMod K → ℂ) (z : ZMod K) : ℂ :=
  ∑ x : ι → ZMod K, if (∑ i, x i) = z then ∏ i, f i (x i) else 0

omit [Fintype ι] in
private theorem char_sum (s : Finset ι) (x : ι → ZMod K) :
    ZMod.stdAddChar (∑ i ∈ s, x i) = ∏ i ∈ s, ZMod.stdAddChar (x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

theorem coeff_bundle (f : ι → ZMod K → ℂ) (k : ZMod K) :
    coeff (bundle f) k = ∏ i, coeff (f i) k := by
  unfold coeff bundle
  simp_rw [sum_mul]
  rw [sum_comm, Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [sum_mul, char_sum, prod_mul_distrib]

theorem slide_bundle (f : ι → ZMod K → ℂ) (W : ZMod K → ℂ) (z : ZMod K) :
    slide (bundle f) W z =
      ∑ x : ι → ZMod K, W ((∑ i, x i) - z) * ∏ i, f i (x i) := by
  unfold slide bundle
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_ite, mul_zero, add_comm z, ← sub_eq_iff_eq_add, sum_ite_eq, mem_univ, ite_true]

/-- The full difference is the sum of all terms with at least one error factor. -/
theorem bundle_sub (P M : ι → ZMod K → ℂ) (z : ZMod K) :
    bundle P z - bundle M z = ∑ s : Finset ι with s ≠ ∅,
      bundle (fun i => if i ∈ s then (fun x => P i x - M i x) else M i) z := by
  let F (s : Finset ι) (i : ι) := if i ∈ s then (fun x => P i x - M i x) else M i
  have he : (∑ s : Finset ι, bundle (F s) z) = bundle P z := by
    unfold bundle
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    by_cases hz : (∑ i, x i) = z
    · simp only [hz, ite_true]
      have h (s : Finset ι) : (∏ i, F s i (x i)) =
          (∏ i ∈ s, (P i (x i) - M i (x i))) * ∏ i ∈ sᶜ, M i (x i) := by
        rw [← prod_mul_prod_compl s (fun i => F s i (x i))]
        congr 1
        · refine prod_congr rfl fun i hi => ?_
          simp [F, hi]
        · refine prod_congr rfl fun i hi => ?_
          simp [F, mem_compl.mp hi]
      simp_rw [h]
      rw [← Fintype.prod_add]
      simp
    · simp [hz]
  have h0 : F ∅ = M := by funext i; simp [F]
  have hh := sum_filter_add_sum_filter_not (univ : Finset (Finset ι))
    (fun s => s = ∅) (fun s => bundle (F s) z)
  rw [he, sum_filter, sum_ite_eq'] at hh
  simp only [mem_univ, ite_true, h0] at hh
  rw [add_comm] at hh
  exact sub_eq_iff_eq_add.mpr hh.symm

noncomputable def damp (γ : ℝ) (f : ZMod K → ℂ) (r : ZMod K) : ℂ :=
  (Real.exp (-γ * r.val) : ℂ) * f r

theorem damp_bundle (γ : ℝ) (f : ι → ZMod K → ℂ)
    (h : ∀ x : ι → ZMod K, (∏ i, f i (x i)) ≠ 0 → (∑ i, (x i).val) < K)
    (z : ZMod K) :
    bundle (fun i => damp γ (f i)) z = damp γ (bundle f) z := by
  unfold damp bundle
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib, mul_ite, mul_zero]
  split_ifs with hx
  · by_cases he : (∏ i, f i (x i)) = 0
    · rw [he, mul_zero, mul_zero]
    have hv : (∑ i, (x i).val) = z.val := by
      rw [← ZMod.val_natCast_of_lt (h x he), Nat.cast_sum]
      simp only [ZMod.natCast_zmod_val, hx]
    rw [← Complex.ofReal_prod, ← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, hv]
  · rfl

theorem recover {w : ℕ} (γ : ℝ) (f : ZMod K → ℂ) (z : ZMod K) (hz : z.val + w ≤ K) :
    (∑ h ∈ range w, f (z + h)) =
      (Real.exp (γ * z.val) : ℂ) * slide (damp γ f) (segment K w γ) z := by
  rw [slide_segment (show w ≤ K by omega), mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hv : (z + i).val = z.val + i := by
    have h : z.val + i < K := by have := mem_range.mp hi; omega
    exact (show (z + i).val = (((z.val + i : ℕ) : ZMod K)).val by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]).trans (ZMod.val_natCast_of_lt h)
  rw [damp, hv, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Real.exp_add, ← Real.exp_add, Nat.cast_add,
    show γ * z.val + γ * i + -γ * ((z.val : ℝ) + i) = 0 by ring,
    Real.exp_zero, Complex.ofReal_one, one_mul]

end BilateralAnchor.Mellin

open Finset MeasureTheory

namespace BilateralAnchor.Mellin

noncomputable def primeGrid {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (δ t l u : ℝ) (r : ZMod K) : ℂ :=
  ∑ p ∈ (Ioc ⌊l⌋₊ ⌊u⌋₊).filter Nat.Prime,
    if (bucket δ p : ZMod K) = r then χ (p : ZMod q) * phase t p else 0

noncomputable def modelGrid (K : ℕ) (δ t l u : ℝ) (r : ZMod K) : ℂ :=
  ∫ y in Set.Ioc l u,
    if (bucket δ y : ZMod K) = r then phase t y / (Real.log y : ℂ) else 0

open scoped Classical in
noncomputable def mainGrid {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (δ t l u : ℝ) (r : ZMod K) : ℂ :=
  if χ = 1 then modelGrid K δ t l u r else 0

noncomputable def errorGrid {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (δ t l u : ℝ) (r : ZMod K) : ℂ :=
  primeGrid χ K δ t l u r - mainGrid χ K δ t l u r

variable {K q : ℕ} [NeZero K]
variable {δ ω β t l u : ℝ}

noncomputable def multiplier (δ β : ℝ) (k r : ZMod K) : ℂ :=
  (Real.exp (-(β * δ) * r.val) : ℂ) * ZMod.stdAddChar (r*k)

theorem multiplier_norm (hδ : 0 < δ) (hb : 0 ≤ β) (k r : ZMod K) :
    ‖multiplier δ β k r‖ ≤ 1 := by
  rw [multiplier, norm_mul, show ‖ZMod.stdAddChar (r*k)‖ = 1 from Circle.norm_coe _,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by
    exact neg_nonpos.mpr (mul_nonneg hb hδ.le)) (Nat.cast_nonneg _))

theorem multiplier_approx {y : ℝ} (hδ : 0 < δ) (ho : 0 ≤ ω)
    (hw : ω * δ = 2 * Real.pi / K) (hb : 0 ≤ β)
    (hK : bucket δ u < K) (hy : 1 ≤ y) (hyu : y ≤ u)
    (t : ℝ) (k : ZMod K) :
    ‖multiplier δ β k (bucket δ y) * phase t y -
       (weight β y : ℂ) * phase (t + ω * (k.valMinAbs : ℝ)) y‖ ≤
      (β + ω * |(k.valMinAbs : ℝ)|) * δ := by
  have h : bucket δ y < K := lt_of_le_of_lt
    (Nat.ceil_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith : 0 < y) hyu) hδ.le)) hK
  rw [multiplier, ZMod.val_natCast_of_lt h, mul_right_comm]
  exact bucket_twist hδ ho hw hb hy t k

theorem coeff_damp (δ β : ℝ) (k : ZMod K) (f : ZMod K → ℂ) :
    coeff (damp (β * δ) f) k = ∑ r, multiplier δ β k r * f r := by
  unfold coeff damp multiplier
  exact sum_congr rfl (fun r _ => mul_right_comm ..)

theorem coeff_primeGrid (χ : DirichletCharacter ℂ q) (δ t l u β : ℝ) (k : ZMod K) :
    coeff (damp (β * δ) (primeGrid χ K δ t l u)) k =
      ∑ p ∈ (Ioc ⌊l⌋₊ ⌊u⌋₊).filter Nat.Prime,
        multiplier δ β k (bucket δ p) * (χ (p : ZMod q) * phase t p) := by
  rw [coeff_damp]
  simp only [primeGrid, mul_sum]
  rw [sum_comm]
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]

private theorem prime_card {u : ℝ} (l : ℝ) (hu : 0 ≤ u) :
    (((Ioc ⌊l⌋₊ ⌊u⌋₊).filter Nat.Prime).card : ℝ) ≤ u := by
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  rw [Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le hu)

theorem primeGrid_bound (χ : DirichletCharacter ℂ q) (hδ : 0 < δ)
    (hb : 0 ≤ β) (hu : 0 ≤ u) (t l : ℝ) (k : ZMod K) :
    ‖coeff (damp (β * δ) (primeGrid χ K δ t l u)) k‖ ≤ u := by
  rw [coeff_primeGrid]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 1 fun p _ => ?_).trans ?_
  · rw [norm_mul, norm_mul, wave_norm, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (multiplier_norm hδ hb _ _)).trans
      (χ.norm_le_one _)
  · simpa only [nsmul_eq_mul, mul_one] using prime_card l hu

theorem primeGrid_approx (χ : DirichletCharacter ℂ q)
    (hδ : 0 < δ) (ho : 0 ≤ ω) (hw : ω * δ = 2 * Real.pi / K)
    (hb : 0 ≤ β) (hK : bucket δ u < K) (hu : 0 ≤ u)
    (t l : ℝ) (k : ZMod K) :
    ‖coeff (damp (β * δ) (primeGrid χ K δ t l u)) k -
        primeSum χ β (t + ω * (k.valMinAbs : ℝ)) l u‖ ≤
      u * ((β + ω * |(k.valMinAbs : ℝ)|) * δ) := by
  rw [coeff_primeGrid, primeSum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ ((β + ω * |(k.valMinAbs : ℝ)|) * δ) fun p hp => ?_).trans ?_
  · obtain ⟨hmem,hp'⟩ := mem_filter.mp hp
    have hy : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_le
    have hyu := (Nat.cast_le.mpr (mem_Ioc.mp hmem).2).trans (Nat.floor_le hu)
    rw [mul_left_comm _ (χ _), mul_left_comm (weight β p : ℂ) (χ _), ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (multiplier_approx hδ ho hw hb hK hy hyu t k)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (prime_card l hu) (by positivity)

end BilateralAnchor.Mellin

open MeasureTheory Finset

namespace BilateralAnchor.Mellin

variable {K : ℕ} [NeZero K] {δ ω β l u : ℝ}

theorem bucket_measurable (δ : ℝ) : Measurable (bucket δ) :=
  (Real.measurable_log.div_const δ).nat_ceil

private theorem density_continuous {y : ℝ} (hy : 1 < y) (t : ℝ) :
    ContinuousAt (fun x => phase t x / (Real.log x : ℂ)) y := by
  have hy' : 0 < y := by linarith
  refine ContinuousAt.div (f := phase t) (g := fun x => (Real.log x : ℂ)) ?_
    (Real.continuousAt_log hy'.ne').ofReal (Complex.ofReal_ne_zero.mpr (Real.log_pos hy).ne')
  unfold phase
  fun_prop (disch := positivity)

theorem grid_density_integrable (hl : 1 < l) (β t u : ℝ) :
    IntegrableOn (fun y => (weight β y : ℂ) * (phase t y / (Real.log y : ℂ)))
      (Set.Ioc l u) := by
  apply IntegrableOn.mono_set _ Set.Ioc_subset_Icc_self
  apply ContinuousOn.integrableOn_Icc
  intro y hy
  have hp := hl.trans_le hy.1
  have hy' : 0 < y := by linarith
  apply ContinuousAt.continuousWithinAt
  exact ((continuousAt_id.rpow_const (Or.inl hy'.ne')).ofReal).mul
    (density_continuous hp t)

omit [NeZero K] in
theorem cell_integrable (hl : 1 < l) (δ t u : ℝ) (r : ZMod K) :
    IntegrableOn (fun y => if (bucket δ y : ZMod K) = r then
      phase t y / (Real.log y : ℂ) else 0) (Set.Ioc l u) := by
  have h0 : ContinuousOn (fun y => phase t y / (Real.log y : ℂ)) (Set.Icc l u) :=
    fun _ hy => (density_continuous (hl.trans_le hy.1) t).continuousWithinAt
  have hs : MeasurableSet {y | (bucket δ y : ZMod K) = r} :=
    (bucket_measurable δ) (Set.to_countable {n : ℕ | (n : ZMod K) = r}).measurableSet
  have he : (fun y => if (bucket δ y : ZMod K) = r then phase t y / (Real.log y : ℂ)
      else 0) = {y | (bucket δ y : ZMod K) = r}.indicator (fun y =>
        phase t y / (Real.log y : ℂ)) := by
    funext y
    by_cases hy : (bucket δ y : ZMod K) = r <;> simp [Set.indicator, hy]
  rw [he]
  exact Integrable.indicator ((h0.integrableOn_Icc (μ := volume)).mono_set
    Set.Ioc_subset_Icc_self) hs

theorem coeff_modelGrid (hl : 1 < l) (δ t u β : ℝ) (k : ZMod K) :
    coeff (damp (β * δ) (modelGrid K δ t l u)) k =
      ∫ y in Set.Ioc l u,
        multiplier δ β k (bucket δ y) * (phase t y / (Real.log y : ℂ)) ∂volume := by
  let F (r : ZMod K) (y : ℝ) :=
    if (bucket δ y : ZMod K) = r then phase t y / (Real.log y : ℂ) else 0
  have hi (r : ZMod K) : IntegrableOn (F r) (Set.Ioc l u) := cell_integrable hl δ t u r
  rw [coeff_damp]
  change (∑ r, multiplier δ β k r * (∫ y in Set.Ioc l u, F r y)) = _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun r _ => (hi r).const_mul (multiplier δ β k r))]
  simp only [F, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]

theorem modelGrid_bound (hl : 1 < l) (hg : 1 ≤ Real.log l) (hu : l ≤ u)
    (hδ : 0 < δ) (hb : 0 ≤ β) (t : ℝ) (k : ZMod K) :
    ‖coeff (damp (β * δ) (modelGrid K δ t l u)) k‖ ≤ u := by
  rw [coeff_modelGrid hl]
  refine (norm_setIntegral_le_of_norm_le_const (C := 1) measure_Ioc_lt_top ?_).trans ?_
  · intro y hy
    have hy' : 1 ≤ Real.log y := hg.trans (Real.log_le_log (by linarith) hy.1.le)
    rw [norm_mul, norm_div, wave_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans_le hy')]
    exact (mul_le_of_le_one_left (by positivity) (multiplier_norm hδ hb _ _)).trans
      (div_le_self zero_le_one hy')
  · rw [Real.volume_real_Ioc_of_le hu]
    linarith

theorem modelGrid_approx (hl : 1 < l) (hg : 1 ≤ Real.log l) (hu : l ≤ u)
    (hδ : 0 < δ) (ho : 0 ≤ ω) (hw : ω * δ = 2 * Real.pi / K)
    (hb : 0 ≤ β) (hK : bucket δ u < K) (t : ℝ) (k : ZMod K) :
    ‖coeff (damp (β * δ) (modelGrid K δ t l u)) k -
        integralModel β (t + ω * (k.valMinAbs : ℝ)) l u‖ ≤
      u * ((β + ω * |(k.valMinAbs : ℝ)|) * δ) := by
  rw [coeff_modelGrid hl, integralModel]
  have hi : IntegrableOn
      (fun y => multiplier δ β k (bucket δ y) * (phase t y / (Real.log y : ℂ)))
      (Set.Ioc l u) := by
    have hbuck : Measurable (fun y => multiplier δ β k (bucket δ y)) :=
      (measurable_of_countable (fun n : ℕ => multiplier δ β k n)).comp (bucket_measurable δ)
    have h0 : ContinuousOn (fun y => phase t y / (Real.log y : ℂ)) (Set.Icc l u) :=
      fun _ hy => (density_continuous (hl.trans_le hy.1) t).continuousWithinAt
    have h1 := (h0.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self
    exact Integrable.bdd_mul h1 hbuck.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => multiplier_norm hδ hb _ _)
  rw [← integral_sub hi (grid_density_integrable hl β _ u)]
  refine (norm_setIntegral_le_of_norm_le_const
    (C := (β + ω * |(k.valMinAbs : ℝ)|) * δ) measure_Ioc_lt_top ?_).trans ?_
  · intro y hy
    have hy' : 1 ≤ Real.log y := hg.trans (Real.log_le_log (by linarith) hy.1.le)
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hy')]
    exact (div_le_self (norm_nonneg _) hy').trans
      (multiplier_approx hδ ho hw hb hK (hl.trans hy.1).le hy.2 t k)
  · rw [Real.volume_real_Ioc_of_le hu, mul_comm u]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)


end BilateralAnchor.Mellin

open Finset

namespace BilateralAnchor.Mellin

variable {K : ℕ} [NeZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem slide_sum_grid (s : ι → Finset ℕ) (b : ℕ → ZMod K) (a : ℕ → ℂ)
    (W : ZMod K → ℂ) (z : ZMod K) :
    slide (bundle (fun i r => ∑ p ∈ s i, if b p = r then a p else 0)) W z =
      ∑ x ∈ Fintype.piFinset s, W ((∑ i, b (x i)) - z) * ∏ i, a (x i) := by
  have h (r : ι → ZMod K) : (∏ i, ∑ p ∈ s i, if b p = r i then a p else 0) =
      ∑ x ∈ Fintype.piFinset s, if (fun i => b (x i)) = r then ∏ i, a (x i) else 0 := by
    rw [prod_univ_sum s (fun i p => if b p = r i then a p else 0)]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with he
    · subst r
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp he
      exact prod_eq_zero (mem_univ i) (by simp [hi])
  rw [slide_bundle]
  simp_rw [h, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]

theorem slide_primeGrid {q : ℕ} (χ : DirichletCharacter ℂ q)
    (δ t : ℝ) (l u : ι → ℝ) (W : ZMod K → ℂ) (z : ZMod K) :
    slide (bundle (fun i => primeGrid χ K δ t (l i) (u i))) W z =
      ∑ x ∈ Fintype.piFinset (fun i => (Ioc ⌊l i⌋₊ ⌊u i⌋₊).filter Nat.Prime),
        W ((∑ i, (bucket δ (x i) : ZMod K)) - z) *
          ∏ i, χ (x i : ZMod q) * phase t (x i) :=
  slide_sum_grid (fun i => (Ioc ⌊l i⌋₊ ⌊u i⌋₊).filter Nat.Prime)
    (fun p : ℕ => (bucket δ p : ZMod K)) (fun p : ℕ => χ (p : ZMod q) * phase t p) W z

end BilateralAnchor.Mellin

open Finset MeasureTheory

namespace BilateralAnchor.Mellin

variable {K : ℕ} [NeZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An arbitrary function of the sum of rounded logarithms can be integrated
directly against the product measure on the prime boxes. -/
theorem slide_modelGrid (δ t : ℝ) (l u : ι → ℝ) (hl : ∀ i, 1 < l i)
    (W : ZMod K → ℂ) (z : ZMod K) :
    slide (bundle (fun i => modelGrid K δ t (l i) (u i))) W z =
      ∫ y : ι → ℝ, W ((∑ i, (bucket δ (y i) : ZMod K)) - z) *
          (∏ i, phase t (y i) / (Real.log (y i) : ℂ))
        ∂Measure.pi (fun i => volume.restrict (Set.Ioc (l i) (u i))) := by
  let μ (i : ι) : Measure ℝ := volume.restrict (Set.Ioc (l i) (u i))
  let F (r : ι → ZMod K) (i : ι) (y : ℝ) :=
    if (bucket δ y : ZMod K) = r i then phase t y / (Real.log y : ℂ) else 0
  let G (r : ι → ZMod K) (y : ι → ℝ) := W ((∑ i, r i) - z) * ∏ i, F r i (y i)
  have hi (r : ι → ZMod K) : Integrable (G r) (Measure.pi μ) :=
    (Integrable.fintype_prod (f := F r) (μ := μ)
      (fun i => cell_integrable (hl i) δ t (u i) (r i))).const_mul _
  have he (r : ι → ZMod K) : W ((∑ i, r i) - z) *
      (∏ i, modelGrid K δ t (l i) (u i) (r i)) = ∫ y, G r y ∂Measure.pi μ := by
    unfold G
    rw [integral_const_mul, integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ) (F r)]
    rfl
  rw [slide_bundle]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun r _ => hi r)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  let v (i : ι) := (bucket δ (y i) : ZMod K)
  change (∑ r, G r y) = _
  rw [sum_eq_single v]
  · simp only [G, F, v, ite_true]
  · intro r _ hr
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hr)
    have hf : F r i (y i) = 0 := by
      change (bucket δ (y i) : ZMod K) ≠ r i at hi
      simp [F, hi]
    unfold G
    rw [prod_eq_zero (mem_univ i) hf, mul_zero]
  · exact fun h => False.elim (h (mem_univ v))

end BilateralAnchor.Mellin

open MeasureTheory Finset
open scoped Classical

namespace BilateralAnchor.Mellin

variable {K : ℕ} [NeZero K] {q : ℕ} {δ l u : ℝ}

theorem bucket_mono (hd : 0 < δ) {y : ℝ} (hy : 0 < y) (hu : y ≤ u) :
    bucket δ y ≤ bucket δ u :=
  Nat.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log hy hu) hd.le)

private theorem bucket_ne (hd : 0 < δ) {y : ℝ} (hy : 0 < y) (hu : y ≤ u)
    {r : ZMod K} (hr : bucket δ u < r.val) : (bucket δ y : ZMod K) ≠ r := by
  intro he
  have hb := (bucket_mono hd hy hu).trans_lt hr
  have ht := ZMod.val_natCast_of_lt (hb.trans r.val_lt)
  rw [he] at ht
  exact (ne_of_lt hb) ht.symm

theorem primeGrid_vanish (χ : DirichletCharacter ℂ q) (hδ : 0 < δ)
    (t l : ℝ) {r : ZMod K} (hr : bucket δ u < r.val) :
    primeGrid χ K δ t l u r = 0 := by
  unfold primeGrid
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨hmem,hp⟩ := mem_filter.mp hp
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hy : (p : ℝ) ≤ u := by
    have h : 0 < ⌊u⌋₊ := hp.pos.trans_le (mem_Ioc.mp hmem).2
    exact (Nat.cast_le.mpr (mem_Ioc.mp hmem).2).trans
      (Nat.floor_le (zero_le_one.trans (Nat.floor_pos.mp h)))
  simp [bucket_ne hδ hp' hy hr]

theorem modelGrid_vanish (hδ : 0 < δ) (hl : 0 ≤ l)
    (t : ℝ) {r : ZMod K} (hr : bucket δ u < r.val) :
    modelGrid K δ t l u r = 0 := by
  unfold modelGrid
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  simp [bucket_ne hδ (hl.trans_lt hy.1) hy.2 hr]

theorem mainGrid_vanish (χ : DirichletCharacter ℂ q) (hδ : 0 < δ)
    (hl : 0 ≤ l) (t : ℝ) {r : ZMod K} (hr : bucket δ u < r.val) :
    mainGrid χ K δ t l u r = 0 := by
  simp [mainGrid, modelGrid_vanish hδ hl t hr]

theorem errorGrid_vanish (χ : DirichletCharacter ℂ q) (hδ : 0 < δ)
    (hl : 0 ≤ l) (t : ℝ) {r : ZMod K} (hr : bucket δ u < r.val) :
    errorGrid χ K δ t l u r = 0 := by
  simp [errorGrid, primeGrid_vanish χ hδ t l hr, mainGrid_vanish χ hδ hl t hr]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [NeZero K] [DecidableEq ι] in
theorem bundle_nowrap (f : ι → ZMod K → ℂ) (b : ι → ℕ)
    (hb : ∑ i, b i < K)
    (h : ∀ i (r : ZMod K), b i < r.val → f i r = 0) (x : ι → ZMod K)
    (hx : (∏ i, f i (x i)) ≠ 0) : (∑ i, (x i).val) < K := by
  refine (sum_le_sum fun i _ => ?_).trans_lt hb
  exact le_of_not_gt fun hi => hx (prod_eq_zero (mem_univ i) (h i (x i) hi))

end BilateralAnchor.Mellin
