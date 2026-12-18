import Conjectures.TriangleLogSaving.SN13.Part1

open Finset
noncomputable section
open Filter MeasureTheory

/-! ### Part 3: Circle method, dyadic shell weighted L² bounds, and master bilinear bound -/

def sn13I : Set ℝ := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
def sn13Er (n : ℕ) (r : ℝ) : ℂ := sn13E (2 * Real.pi * (n : ℝ) * r)
def sn13Z (s : Finset ℕ) (f : ℕ → ℂ) (r : ℝ) : ℂ := ∑ n ∈ s, f n * sn13Er n r
def sn13K (h : ℕ) (r : ℝ) : ℂ := ∑ j ∈ range h, sn13Er j r
def sn13W (X r : ℝ) : ℝ := if r = 0 then X else min X (1 / |r|)
def sn13D (I : Finset ℕ) (N : ℕ) (f g : ℕ → ℂ) : ℂ :=
  ∑ n ∈ I, ∑ m ∈ I, if n + m ≤ N then ((ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * f n * g m else 0

lemma sn13Erc (n : ℕ) : Continuous (sn13Er n) := by unfold sn13Er sn13E; fun_prop
lemma sn13Zc (s : Finset ℕ) (f : ℕ → ℂ) : Continuous (sn13Z s f) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (sn13Erc n)
lemma sn13Kc (h : ℕ) : Continuous (sn13K h) :=
  continuous_finsetSum _ fun n _ => sn13Erc n
lemma sn13Ern (n : ℕ) (r : ℝ) : ‖sn13Er n r‖ = 1 := by simp [sn13Er, sn13E, Complex.norm_exp]
lemma sn13Era (i j : ℕ) (r : ℝ) : sn13Er (i + j) r = sn13Er i r * sn13Er j r := by
  unfold sn13Er sn13E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma sn13Ortho (n m : ℕ) :
    (∫ r in sn13I, sn13Er n r * star (sn13Er m r)) = if n = m then (1 : ℂ) else 0 := by
  by_cases he : n = m
  · subst m
    have hmul (r : ℝ) : sn13Er n r * star (sn13Er n r) = 1 := by
      rw [show star (sn13Er n r) = starRingEnd ℂ (sn13Er n r) from rfl, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, sn13Ern]
      norm_num
    simp only [hmul, ↓reduceIte]
    rw [setIntegral_const, sn13I, Real.volume_real_Icc, Complex.real_smul]
    norm_num
  · rw [ite_eq_right he]
    let c := ((n : ℂ) - (m : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)
    have hc : c ≠ 0 := by
      unfold c
      exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast he))
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    have hc' : Complex.exp c = 1 := by
      simpa [c] using Complex.exp_int_mul_two_pi_mul_I ((n : ℤ) - m)
    have eq : (fun r => sn13Er n r * star (sn13Er m r)) = fun r : ℝ => Complex.exp (c * r) := by
      funext r
      unfold sn13Er sn13E c
      rw [show ∀ z : ℂ, star z = starRingEnd ℂ z from fun _ => rfl, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    unfold sn13I
    rw [eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
      integral_exp_mul_complex hc]
    rw [show c * ((1 / 2 : ℝ) : ℂ) = c * ((-(1 / 2 : ℝ)) : ℂ) + c by push_cast; ring, Complex.exp_add, hc']
    simp

lemma sn13IntSum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℂ} (h : ∀ i, Continuous (F i)) :
    (∫ r in sn13I, ∑ i ∈ s, F i r) = ∑ i ∈ s, ∫ r in sn13I, F i r :=
  integral_finsetSum s fun i _ => (h i).continuousOn.integrableOn_Icc

lemma sn13Coeff (s : Finset ℕ) (f : ℕ → ℂ) (m : ℕ) :
    (∫ r in sn13I, sn13Z s f r * star (sn13Er m r)) = if m ∈ s then f m else 0 := by
  have he (n : ℕ) : Continuous (fun r => f n * (sn13Er n r * star (sn13Er m r))) :=
    continuous_const.mul ((sn13Erc n).mul (sn13Erc m).star)
  simp only [sn13Z, sum_mul, mul_assoc]
  rw [sn13IntSum he]
  simp only [integral_const_mul, sn13Ortho, mul_ite, mul_one, mul_zero]
  simp

lemma sn13ParsevalZ (s : Finset ℕ) (f : ℕ → ℂ) :
    (∫ r in sn13I, ‖sn13Z s f r‖ ^ 2) = ∑ n ∈ s, ‖f n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  have he : (fun r => ((‖sn13Z s f r‖ ^ 2 : ℝ) : ℂ)) =
      fun r => ∑ m ∈ s, star (f m) * (sn13Z s f r * star (sn13Er m r)) := by
    funext r
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    conv_lhs => rhs; unfold sn13Z
    rw [map_sum, mul_sum]
    exact sum_congr rfl fun m _ => by
      rw [map_mul]
      simp only [show ∀ q : ℂ, starRingEnd ℂ q = star q from fun _ => rfl]
      ring
  rw [he, sn13IntSum (F := fun m r => star (f m) * (sn13Z s f r * star (sn13Er m r)))
    (fun m => continuous_const.mul ((sn13Zc s f).mul (sn13Erc m).star))]
  refine sum_congr rfl fun m hm => ?_
  rw [integral_const_mul, sn13Coeff, ite_eq_left hm, mul_comm,
    show ∀ z : ℂ, star z = starRingEnd ℂ z from fun _ => rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma sn13Triple (s : Finset ℕ) (f g : ℕ → ℂ) (B : ℕ) :
    (∫ r in sn13I, sn13Z s f r * sn13Z s g r * star (sn13K (B + 1) r)) =
      ∑ n ∈ s, ∑ m ∈ s, if n + m ≤ B then f n * g m else 0 := by
  have hc (n m : ℕ) : Continuous (fun r => f n * g m * (sn13Er (n + m) r * star (sn13K (B + 1) r))) :=
    continuous_const.mul ((sn13Erc _).mul (sn13Kc _).star)
  have he (j : ℕ) : (∫ r in sn13I, sn13Er j r * star (sn13K (B + 1) r)) =
      if j ≤ B then (1 : ℂ) else 0 := by
    simp only [sn13K, star_sum, mul_sum]
    rw [sn13IntSum (F := fun m r => sn13Er j r * star (sn13Er m r)) (fun m => (sn13Erc _).mul (sn13Erc _).star)]
    simp_rw [sn13Ortho]
    simp
  have eq (r : ℝ) : sn13Z s f r * sn13Z s g r * star (sn13K (B + 1) r) =
      ∑ n ∈ s, ∑ m ∈ s, f n * g m * (sn13Er (n + m) r * star (sn13K (B + 1) r)) := by
    unfold sn13Z
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun m _ => by rw [sn13Era]; ring
  simp_rw [eq]
  rw [sn13IntSum (F := fun n r => ∑ m ∈ s, f n * g m * (sn13Er (n + m) r * star (sn13K (B + 1) r)))
    (fun n => continuous_finsetSum _ fun m _ => hc n m)]
  refine sum_congr rfl fun n _ => ?_
  rw [sn13IntSum (hc n)]
  refine sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, he]
  split_ifs <;> ring

lemma sn13Geom (h : ℕ) (r : ℝ) :
    ‖sn13K h r‖ * ‖sn13Er 1 r - 1‖ = ‖sn13Er h r - 1‖ := by
  have he (n : ℕ) : sn13Er n r = sn13Er 1 r ^ n := by
    induction n with
    | zero => simp [sn13Er, sn13E]
    | succ n ih => rw [sn13Era, ih, pow_succ]
  rw [← norm_mul]
  unfold sn13K
  rw [show (∑ j ∈ range h, sn13Er j r) = ∑ j ∈ range h, sn13Er 1 r ^ j from sum_congr rfl (fun j _ => he j)]
  rw [geom_sum_mul, he h]

lemma sn13Chord (n : ℕ) (r : ℝ) (h : (n : ℝ) * |r| ≤ 1 / 2) :
    4 * ((n : ℝ) * |r|) ≤ ‖sn13Er n r - 1‖ := by
  rw [sn13Er, sn13E, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have eq : |2 * Real.pi * (n : ℝ) * r / 2| = Real.pi * ((n : ℝ) * |r|) := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (n : ℝ)),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have he := Real.mul_abs_le_abs_sin (x := 2 * Real.pi * n * r / 2)
    (by rw [eq]; nlinarith [Real.pi_pos])
  rw [eq, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at he
  linarith

lemma sn13KUpper {X r : ℝ} (hr : r ∈ sn13I) (hX : 4 ≤ X) :
    ‖sn13K (⌊2 * X⌋₊ + 1) r‖ ≤ 3 * sn13W X r := by
  let h := ⌊2 * X⌋₊ + 1
  have hu : ‖sn13K h r‖ ≤ 3 * X := by
    refine (norm_sum_le _ _).trans ?_
    simp only [sn13Ern, sum_const, card_range, nsmul_eq_mul, mul_one, h, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2 * X by linarith)]
  unfold sn13W
  split_ifs with e
  · exact hu
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)]
  refine le_min hu ?_
  have hb := sn13Chord 1 r (by simpa using (abs_le.mpr hr : |r| ≤ 1 / 2))
  rw [Nat.cast_one, one_mul] at hb
  have hc := mul_le_mul_of_nonneg_left hb (norm_nonneg (sn13K h r))
  rw [sn13Geom] at hc
  have hd := norm_sub_le (sn13Er h r) 1
  rw [sn13Ern, norm_one] at hd
  rw [← mul_div_assoc, le_div_iff₀ (abs_pos.mpr e)]
  change ‖sn13K h r‖ * |r| ≤ _
  nlinarith

lemma sn13W0 {X : ℝ} (hx : 4 ≤ X) (r : ℝ) :
    0 ≤ sn13W X r ∧ sn13W X r ≤ X ∧ sn13W X r * |r| ≤ 1 := by
  unfold sn13W
  split_ifs with he
  · subst r; simp; linarith
  exact ⟨le_min (by linarith) (by positivity), min_le_left _ _,
    (le_div_iff₀ (abs_pos.mpr he)).mp (min_le_right _ _)⟩

lemma sn13Wint {X : ℝ} (hx : 4 ≤ X) (f : ℝ → ℂ) (hf : Continuous f) :
    IntegrableOn (fun r => ‖f r‖ ^ 2 * sn13W X r) sn13I := by
  have hm : Measurable (sn13W X) := by
    unfold sn13W
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const (by fun_prop)
  have hi : IntegrableOn (fun r => ‖f r‖ ^ 2 * X) sn13I :=
    ((hf.norm.pow 2).mul continuous_const).continuousOn.integrableOn_Icc
  apply Integrable.mono' hi (((hf.norm.pow 2).measurable.mul hm).aestronglyMeasurable)
  filter_upwards with r
  simp only [Pi.mul_apply, Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sn13W0 hx r).1)]
  exact mul_le_mul_of_nonneg_left (sn13W0 hx r).2.1 (sq_nonneg _)

lemma sn13WIntLe {X : ℝ} (hx : 4 ≤ X) :
    (∫ r in sn13I, sn13W X r) ≤ 4 * Real.log X := by
  have hm : Measurable (sn13W X) := by
    unfold sn13W
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const (by fun_prop)
  have hint_const : IntegrableOn (fun _ : ℝ => X) (Set.Icc (-(1 / X)) (1 / X)) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hint_pos : IntegrableOn (fun r : ℝ => 1 / r) (Set.Ioc (1 / X) (1 / 2)) := by
    have hc : ContinuousOn (fun r : ℝ => 1 / r) (Set.Icc (1 / X) (1 / 2)) := by
      refine ContinuousOn.div continuousOn_const continuousOn_id fun r hr => ?_
      have : 0 < 1 / X := by positivity
      linarith [hr.1]
    exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint_neg : IntegrableOn (fun r : ℝ => -(1 / r)) (Set.Ico (-(1 / 2)) (-(1 / X))) := by
    have hc : ContinuousOn (fun r : ℝ => -(1 / r)) (Set.Icc (-(1 / 2)) (-(1 / X))) := by
      refine (ContinuousOn.div continuousOn_const continuousOn_id fun r hr => ?_).neg
      have hpos : (0 : ℝ) < 1 / X := by positivity
      have hneg : -(1 / X) < 0 := neg_lt_zero.mpr hpos
      dsimp at hr ⊢
      linarith [hr.2]
    exact (hc.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  have h1 : 0 < 1 / X := by positivity
  have h2 : 1 / X ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hW_int : IntegrableOn (sn13W X) sn13I := by
    have hi := sn13Wint hx (fun _ => (1 : ℂ)) continuous_const
    simpa only [norm_one, one_pow, one_mul] using hi
  have hsplit : (∫ r in sn13I, sn13W X r) =
      (∫ r in Set.Ico (-(1 / 2 : ℝ)) (-(1 / X)), sn13W X r) +
      (∫ r in Set.Icc (-(1 / X)) (1 / X), sn13W X r) +
      (∫ r in Set.Ioc (1 / X) (1 / 2), sn13W X r) := by
    have hi1 : IntegrableOn (sn13W X) (Set.Ico (-(1 / 2 : ℝ)) (-(1 / X))) :=
      hW_int.mono_set (fun r hr => ⟨hr.1, hr.2.le.trans (by linarith)⟩)
    have hi2 : IntegrableOn (sn13W X) (Set.Icc (-(1 / X)) (1 / X)) :=
      hW_int.mono_set (fun r hr => ⟨(by linarith : -(1 / 2 : ℝ) ≤ -(1 / X)).trans hr.1, hr.2.trans h2⟩)
    have hi3 : IntegrableOn (sn13W X) (Set.Ioc (1 / X) (1 / 2)) :=
      hW_int.mono_set (fun r hr => ⟨(by linarith : -(1 / 2 : ℝ) ≤ 1 / X).trans hr.1.le, hr.2⟩)
    have hdisj12 : Disjoint (Set.Ico (-(1 / 2 : ℝ)) (-(1 / X))) (Set.Icc (-(1 / X)) (1 / X)) :=
      Set.disjoint_left.mpr fun _ h1' h2' => not_le_of_gt h1'.2 h2'.1
    have hdisj123 : Disjoint (Set.Ico (-(1 / 2 : ℝ)) (-(1 / X)) ∪ Set.Icc (-(1 / X)) (1 / X)) (Set.Ioc (1 / X) (1 / 2)) :=
      Set.disjoint_left.mpr fun r h12 h3' => by
        rcases h12 with h1' | h2'
        · linarith [h1'.2, h3'.1]
        · exact not_le_of_gt h3'.1 h2'.2
    have hunion : sn13I = (Set.Ico (-(1 / 2 : ℝ)) (-(1 / X)) ∪ Set.Icc (-(1 / X)) (1 / X)) ∪ Set.Ioc (1 / X) (1 / 2) := by
      ext r; simp only [sn13I, Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_Ioc]
      constructor
      · intro ⟨hr1, hr2⟩
        rcases lt_or_ge r (-(1 / X)) with hlt | hge
        · left; left; exact ⟨hr1, hlt⟩
        · rcases le_or_gt r (1 / X) with hle | hgt
          · left; right; exact ⟨hge, hle⟩
          · right; exact ⟨hgt, hr2⟩
      · rintro ((⟨h1', h2'⟩ | ⟨h1', h2'⟩) | ⟨h1', h2'⟩) <;> constructor <;> linarith
    rw [hunion, setIntegral_union hdisj123 measurableSet_Ioc (hi1.union hi2) hi3,
      setIntegral_union hdisj12 measurableSet_Icc hi1 hi2]
  have hi_mid : (∫ r in Set.Icc (-(1 / X)) (1 / X), sn13W X r) ≤ 2 := by
    have hi : IntegrableOn (sn13W X) (Set.Icc (-(1 / X)) (1 / X)) :=
      hW_int.mono_set (fun r hr => ⟨(by linarith : -(1 / 2 : ℝ) ≤ -(1 / X)).trans hr.1, hr.2.trans h2⟩)
    refine (integral_mono hi hint_const fun r => (sn13W0 hx r).2.1).trans ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
    have hle : -(1 / X) ≤ 1 / X := by linarith
    rw [max_eq_left (sub_nonneg.mpr hle)]
    calc
      (1 / X - -(1 / X)) * X = 2 := by field_simp [show X ≠ 0 by linarith]; ring
      _ ≤ 2 := le_rfl
  have hi_pos : (∫ r in Set.Ioc (1 / X) (1 / 2), sn13W X r) ≤ Real.log X := by
    have hi : IntegrableOn (sn13W X) (Set.Ioc (1 / X) (1 / 2)) :=
      hW_int.mono_set (fun r hr => ⟨(by linarith : -(1 / 2 : ℝ) ≤ 1 / X).trans hr.1.le, hr.2⟩)
    refine (setIntegral_mono_on hi hint_pos measurableSet_Ioc fun r hr => ?_).trans ?_
    · have hr0 : r ≠ 0 := (h1.trans hr.1).ne'
      have hpos : 0 < r := h1.trans hr.1
      unfold sn13W
      rw [ite_eq_right hr0, abs_of_pos hpos]
      exact min_le_right _ _
    · have h_inv : (fun r : ℝ => 1 / r) = fun r => r⁻¹ := by funext r; exact one_div r
      have hlog_inv1 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have hlog_inv2 : Real.log (1 / X) = -Real.log X := by rw [one_div, Real.log_inv]
      rw [← intervalIntegral.integral_of_le h2, h_inv, integral_inv_of_pos h1 (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [Real.log_div (by norm_num) h1.ne', hlog_inv1, hlog_inv2]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
  have hi_neg : (∫ r in Set.Ico (-(1 / 2 : ℝ)) (-(1 / X)), sn13W X r) ≤ Real.log X := by
    have hi : IntegrableOn (sn13W X) (Set.Ico (-(1 / 2 : ℝ)) (-(1 / X))) :=
      hW_int.mono_set (fun r hr => ⟨hr.1, hr.2.le.trans (by linarith)⟩)
    refine (setIntegral_mono_on hi hint_neg measurableSet_Ico fun r hr => ?_).trans ?_
    · have hrneg : r < 0 := hr.2.trans_le (by linarith)
      unfold sn13W
      rw [ite_eq_right hrneg.ne, abs_of_neg hrneg]
      exact (min_le_right _ _).trans_eq (by rw [div_neg])
    · rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -(1 / 2 : ℝ) ≤ -(1 / X))]
      have hneg_inv : (∫ r in -(1 / 2 : ℝ)..-(1 / X), -(1 / r)) = ∫ r in (1 / X)..(1 / 2), 1 / r := by
        have hf : (fun r : ℝ => -(1 / r)) = fun r => 1 / (-r) := by funext r; ring
        rw [hf, intervalIntegral.integral_comp_neg (fun r : ℝ => 1 / r), neg_neg, neg_neg]
      have h_inv : (fun r : ℝ => 1 / r) = fun r => r⁻¹ := by funext r; exact one_div r
      have hlog_inv1 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have hlog_inv2 : Real.log (1 / X) = -Real.log X := by rw [one_div, Real.log_inv]
      rw [hneg_inv, h_inv, integral_inv_of_pos h1 (by norm_num : (0 : ℝ) < 1 / 2),
        Real.log_div (by norm_num) h1.ne', hlog_inv1, hlog_inv2]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
  have h2log : 2 ≤ 2 * Real.log X := by
    have : 1 ≤ Real.log X := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hx
      have h4 : (1 : ℝ) ≤ Real.log 4 := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        have hsq : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith
      linarith
    linarith
  linarith [hsplit, hi_neg, hi_mid, hi_pos, h2log]

lemma sn13ComplexCS {ι : Type*} (s : Finset ι) (w : ι → ℂ) (z : ι → ℂ) :
    ‖∑ i ∈ s, w i * z i‖ ^ 2 ≤ (∑ i ∈ s, ‖w i‖) * ∑ i ∈ s, ‖w i‖ * ‖z i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have hc := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt ‖w i‖) (fun i => Real.sqrt ‖w i‖ * ‖z i‖)
  simp only [← mul_assoc, ← sq, mul_pow] at hc
  have hh : (∑ i ∈ s, Real.sqrt ‖w i‖ ^ 2) = ∑ i ∈ s, ‖w i‖ :=
    sum_congr rfl fun i _ => Real.sq_sqrt (norm_nonneg _)
  rw [hh] at hc
  have he : (∑ i ∈ s, ‖w i * z i‖) = ∑ i ∈ s, Real.sqrt ‖w i‖ ^ 2 * ‖z i‖ := by
    refine sum_congr rfl fun i _ => ?_
    rw [norm_mul, Real.sq_sqrt (norm_nonneg _)]
  rw [he]
  exact hc.trans_eq (congrArg _ (sum_congr rfl fun i _ => by rw [Real.sq_sqrt (norm_nonneg _)]))

lemma sn13RealCS {ι : Type*} (s : Finset ι) (w : ι → ℝ) (z : ι → ℂ) :
    ‖∑ i ∈ s, (w i : ℂ) * z i‖ ^ 2 ≤ (∑ i ∈ s, |w i|) * ∑ i ∈ s, |w i| * ‖z i‖ ^ 2 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using sn13ComplexCS s (fun i => (w i : ℂ)) z

def sn13SN10Hyp (C : ℝ) : Prop :=
  ∀ (X t : ℝ) (a b : ℕ), 4 ≤ X → X / 2 ≤ (a : ℝ) → a ≤ b → (b : ℝ) ≤ 2 * X → |t| ≤ 3 * Real.sqrt X →
    (∫ r in sn13I, ‖∑ n ∈ Icc a b,
      ((ArithmeticFunction.vonMangoldt n - 1 : ℝ) : ℂ) * sn13P t ((n : ℝ) / X) *
      (Real.sqrt (X / (n : ℝ)) : ℂ) * sn13Er n r‖ ^ 2 * sn13W X r) ≤
      C * X * Real.log X ^ 9

lemma sn13WeightedL2_SN10 {C10 X Mα : ℝ} {N : ℕ} {a₀ b₀ : ℕ}
    (hC10 : 0 < C10) (hSN10 : sn13SN10Hyp C10) (hN : 100 ≤ N) (hX : 4 ≤ X)
    (ha₀ : X / 2 ≤ (a₀ : ℝ)) (hab₀ : a₀ ≤ b₀) (hb₀ : (b₀ : ℝ) ≤ 2 * X)
    (Γ : Finset ℝ) (mΓ : ℝ → ℝ) (hmΓ_pos : ∀ y ∈ Γ, 0 ≤ mΓ y)
    {Mtot : ℝ} (hMtot : ∑ y ∈ Γ, mΓ y ≤ Mtot)
    (hΓ_bd : ∀ y ∈ Γ, |y| ≤ 3 * Real.sqrt X)
    (c : ℝ → ℂ) (hc : ∀ y ∈ Γ, ‖c y‖ ≤ mΓ y)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (α : ℕ → ℝ) (hMα : |α b₀| + ∑ j ∈ Ico a₀ b₀, |α j - α (j + 1)| ≤ Mα) :
    (∫ r in sn13I, ‖∑ n ∈ Icc a₀ b₀, ((ArithmeticFunction.vonMangoldt n - 1 : ℝ) : ℂ) *
      ((α n : ℂ) * ∑ y ∈ Γ, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)) * sn13Er n r‖ ^ 2 *
      sn13W X r) ≤ C10 * Mα ^ 2 * Mtot ^ 2 * Real.log X ^ 9 := by
  have hXp : 0 < X := by linarith
  have hMα0 : 0 ≤ Mα := le_trans (add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)) hMα
  have hMtot0 : 0 ≤ Mtot := le_trans (sum_nonneg hmΓ_pos) hMtot
  let δ : ℕ → ℝ := fun j => (if j = b₀ then α b₀ else α j - α (j + 1)) / Real.sqrt X
  let Z (j : ℕ) (y : ℝ) (r : ℝ) : ℂ :=
    ∑ n ∈ Icc a₀ j, ((ArithmeticFunction.vonMangoldt n - 1 : ℝ) : ℂ) *
      sn13P (σ * y) ((n : ℝ) / X) * (Real.sqrt (X / (n : ℝ)) : ℂ) * sn13Er n r
  let S (j : ℕ) (r : ℝ) : ℂ := ∑ y ∈ Γ, c y * Z j y r
  let f_lam : ℝ → ℂ := fun r => ∑ n ∈ Icc a₀ b₀, ((ArithmeticFunction.vonMangoldt n - 1 : ℝ) : ℂ) *
    ((α n : ℂ) * ∑ y ∈ Γ, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)) * sn13Er n r
  have hf_eq (r : ℝ) : f_lam r = ∑ j ∈ Icc a₀ b₀, (δ j : ℂ) * S j r := by
    have hα_tel (n : ℕ) (hn : n ∈ Icc a₀ b₀) :
        (α n : ℂ) / (Real.sqrt X : ℂ) = ∑ j ∈ Icc a₀ b₀, if n ≤ j then (δ j : ℂ) else 0 := by
      have hn' := mem_Icc.mp hn
      rw [← sum_filter, show (Icc a₀ b₀).filter (n ≤ ·) = Icc n b₀ by
        ext j; simp only [mem_Icc, mem_filter]; omega]
      have hico : Icc n b₀ = insert b₀ (Ico n b₀) := by
        ext j; simp only [mem_insert, mem_Icc, mem_Ico]; omega
      rw [hico, sum_insert (by simp)]
      have htel : ∑ j ∈ Ico n b₀, (δ j : ℂ) = ((α n - α b₀ : ℝ) : ℂ) / (Real.sqrt X : ℂ) := by
        have hs : ∑ j ∈ Ico n b₀, (if j = b₀ then α b₀ else α j - α (j + 1)) = α n - α b₀ := by
          calc
            ∑ j ∈ Ico n b₀, (if j = b₀ then α b₀ else α j - α (j + 1))
                = ∑ j ∈ Ico n b₀, (α j - α (j + 1)) :=
                  sum_congr rfl fun j hj => ite_eq_right (mem_Ico.mp hj).2.ne
            _ = α n - α b₀ := by
              have hsub := sum_Ico_sub α hn'.2
              have hneg : ∑ j ∈ Ico n b₀, (α j - α (j + 1)) = -(∑ j ∈ Ico n b₀, (α (j + 1) - α j)) := by
                rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
              linarith
        simp only [δ, div_eq_mul_inv, Complex.ofReal_div, Complex.ofReal_sub, ← sum_mul, ← Complex.ofReal_sum, hs]
        push_cast
        ring
      rw [htel]
      simp only [δ, ↓reduceIte, Complex.ofReal_div]
      push_cast
      ring
    have hterm (n : ℕ) (hn : n ∈ Icc a₀ b₀) :
        ((ArithmeticFunction.vonMangoldt n - 1 : ℝ) : ℂ) *
          ((α n : ℂ) * ∑ y ∈ Γ, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)) * sn13Er n r =
        ((α n : ℂ) / (Real.sqrt X : ℂ)) * ∑ y ∈ Γ, c y *
          (((ArithmeticFunction.vonMangoldt n - 1 : ℝ) : ℂ) *
            sn13P (σ * y) ((n : ℝ) / X) * (Real.sqrt (X / (n : ℝ)) : ℂ) * sn13Er n r) := by
      have hn0 : (0 : ℝ) < n := by linarith [ha₀.trans (Nat.cast_le.mpr (mem_Icc.mp hn).1)]
      have hsq_eq : (Real.sqrt (X / (n : ℝ)) : ℂ) / (Real.sqrt X : ℂ) = ((Real.sqrt n : ℝ)⁻¹ : ℂ) := by
        rw [Real.sqrt_div hXp.le]
        push_cast
        have hXsq : (Real.sqrt X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hXp).ne'
        have hnsq : (Real.sqrt n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn0).ne'
        field_simp [hXsq, hnsq]
      simp only [mul_sum, sum_mul, sum_div]
      refine sum_congr rfl fun y _ => ?_
      calc
        ((ArithmeticFunction.vonMangoldt n - 1 : ℝ) : ℂ) *
            ((α n : ℂ) * (c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ))) * sn13Er n r
            = (α n : ℂ) * (c y * (((ArithmeticFunction.vonMangoldt n - 1 : ℝ) : ℂ) *
                sn13P (σ * y) ((n : ℝ) / X) * sn13Er n r * ((Real.sqrt n : ℝ)⁻¹ : ℂ))) := by
              rw [div_eq_mul_inv]; push_cast; ring
        _ = (α n : ℂ) * (c y * (((ArithmeticFunction.vonMangoldt n - 1 : ℝ) : ℂ) *
                sn13P (σ * y) ((n : ℝ) / X) * sn13Er n r * ((Real.sqrt (X / (n : ℝ)) : ℂ) / (Real.sqrt X : ℂ)))) := by
              rw [hsq_eq]
        _ = (α n : ℂ) / (Real.sqrt X : ℂ) * (c y * (((ArithmeticFunction.vonMangoldt n - 1 : ℝ) : ℂ) *
                sn13P (σ * y) ((n : ℝ) / X) * (Real.sqrt (X / (n : ℝ)) : ℂ) * sn13Er n r)) := by
              ring
    calc
      f_lam r = ∑ n ∈ Icc a₀ b₀, ((α n : ℂ) / (Real.sqrt X : ℂ)) * ∑ y ∈ Γ, c y *
          (((ArithmeticFunction.vonMangoldt n - 1 : ℝ) : ℂ) *
            sn13P (σ * y) ((n : ℝ) / X) * (Real.sqrt (X / (n : ℝ)) : ℂ) * sn13Er n r) :=
          sum_congr rfl hterm
      _ = ∑ n ∈ Icc a₀ b₀, ∑ j ∈ Icc a₀ b₀, if n ≤ j then (δ j : ℂ) * ∑ y ∈ Γ, c y *
          (((ArithmeticFunction.vonMangoldt n - 1 : ℝ) : ℂ) *
            sn13P (σ * y) ((n : ℝ) / X) * (Real.sqrt (X / (n : ℝ)) : ℂ) * sn13Er n r) else 0 := by
          refine sum_congr rfl fun n hn => ?_
          rw [hα_tel n hn, sum_mul]
          refine sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
      _ = ∑ j ∈ Icc a₀ b₀, (δ j : ℂ) * S j r := by
          rw [sum_comm]
          refine sum_congr rfl fun j hj => ?_
          have hj' := mem_Icc.mp hj
          rw [← sum_filter, show (Icc a₀ b₀).filter (· ≤ j) = Icc a₀ j by
            ext n; simp only [mem_Icc, mem_filter]; omega]
          unfold S Z
          simp_rw [mul_sum]
          rw [sum_comm]
  have hδ_sum : ∑ j ∈ Icc a₀ b₀, |δ j| ≤ Mα / Real.sqrt X := by
    have hsplit : Icc a₀ b₀ = insert b₀ (Ico a₀ b₀) := by
      ext j; simp only [mem_insert, mem_Icc, mem_Ico]; omega
    rw [hsplit, sum_insert (by simp)]
    have h1 : |δ b₀| = |α b₀| / Real.sqrt X := by
      simp [δ, abs_div, abs_of_pos (Real.sqrt_pos.mpr hXp)]
    have h2 : ∑ j ∈ Ico a₀ b₀, |δ j| = (∑ j ∈ Ico a₀ b₀, |α j - α (j + 1)|) / Real.sqrt X := by
      rw [sum_div]
      refine sum_congr rfl fun j hj => ?_
      simp [δ, ite_eq_right (mem_Ico.mp hj).2.ne, abs_div,
        abs_of_pos (Real.sqrt_pos.mpr hXp)]
    rw [h1, h2, ← add_div]
    exact div_le_div_of_nonneg_right hMα (Real.sqrt_nonneg _)
  have hδ_nn : 0 ≤ ∑ j ∈ Icc a₀ b₀, |δ j| := sum_nonneg fun _ _ => abs_nonneg _
  have hfc : Continuous f_lam := by
    unfold f_lam
    exact continuous_finsetSum _ fun _ _ => continuous_const.mul (sn13Erc _)
  have hSc (j : ℕ) : Continuous (S j) := continuous_finsetSum _ fun y _ =>
    continuous_const.mul (continuous_finsetSum _ fun n _ => continuous_const.mul (sn13Erc n))
  have hZc (j : ℕ) (y : ℝ) : Continuous (Z j y) :=
    continuous_finsetSum _ fun n _ => continuous_const.mul (sn13Erc n)
  let G_inner (j : ℕ) (y : ℝ) (r : ℝ) := ‖Z j y r‖ ^ 2 * sn13W X r
  have hint_G (j : ℕ) (y : ℝ) : IntegrableOn (G_inner j y) sn13I := sn13Wint hX (Z j y) (hZc j y)
  have hint_S (j : ℕ) : IntegrableOn (fun r => |δ j| * (Mtot * ∑ y ∈ Γ, mΓ y * G_inner j y r)) sn13I := by
    refine (Integrable.const_mul ?_ _).const_mul _
    exact integrable_finsetSum Γ fun y hy => (hint_G j y).const_mul _
  have hint_tot : IntegrableOn (fun r => (∑ i ∈ Icc a₀ b₀, |δ i|) *
      ∑ j ∈ Icc a₀ b₀, |δ j| * (Mtot * ∑ y ∈ Γ, mΓ y * G_inner j y r)) sn13I :=
    (integrable_finsetSum _ fun j _ => hint_S j).const_mul _
  have hpt (r : ℝ) : ‖f_lam r‖ ^ 2 * sn13W X r ≤ (∑ i ∈ Icc a₀ b₀, |δ i|) *
      ∑ j ∈ Icc a₀ b₀, |δ j| * (Mtot * ∑ y ∈ Γ, mΓ y * G_inner j y r) := by
    rw [hf_eq r]
    have hcs1 := sn13RealCS (Icc a₀ b₀) δ (fun j => S j r)
    have hcs2 (j : ℕ) : ‖S j r‖ ^ 2 ≤ Mtot * ∑ y ∈ Γ, mΓ y * ‖Z j y r‖ ^ 2 := by
      have hc0 := sn13ComplexCS Γ c (fun y => Z j y r)
      have hA : ∑ y ∈ Γ, ‖c y‖ ≤ Mtot := (sum_le_sum fun y hy => hc y hy).trans hMtot
      have hB : ∑ y ∈ Γ, ‖c y‖ * ‖Z j y r‖ ^ 2 ≤ ∑ y ∈ Γ, mΓ y * ‖Z j y r‖ ^ 2 :=
        sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (hc y hy) (sq_nonneg _)
      exact hc0.trans (mul_le_mul hA hB (sum_nonneg fun y _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) hMtot0)
    have hcomb : ‖∑ j ∈ Icc a₀ b₀, (δ j : ℂ) * S j r‖ ^ 2 ≤ (∑ i ∈ Icc a₀ b₀, |δ i|) *
        ∑ j ∈ Icc a₀ b₀, |δ j| * (Mtot * ∑ y ∈ Γ, mΓ y * ‖Z j y r‖ ^ 2) := by
      refine hcs1.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hcs2 j) (abs_nonneg _)) hδ_nn)
    refine (mul_le_mul_of_nonneg_right hcomb (sn13W0 hX r).1).trans_eq ?_
    rw [mul_assoc]
    congr 1
    simp only [G_inner, sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun y _ => by ring
  have hint_f : IntegrableOn (fun r => ‖f_lam r‖ ^ 2 * sn13W X r) sn13I := sn13Wint hX f_lam hfc
  refine (integral_mono hint_f hint_tot hpt).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hint_S j]
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hterm_j (j : ℕ) (hj : j ∈ Icc a₀ b₀) :
      (∫ r in sn13I, |δ j| * (Mtot * ∑ y ∈ Γ, mΓ y * G_inner j y r)) ≤
        |δ j| * (Mtot ^ 2 * (C10 * X * Real.log X ^ 9)) := by
    rw [integral_const_mul, integral_const_mul, integral_finsetSum Γ fun y hy => (hint_G j y).const_mul _]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hys (y : ℝ) (hy : y ∈ Γ) : (∫ r in sn13I, G_inner j y r) ≤ C10 * X * Real.log X ^ 9 := by
      have hj' := mem_Icc.mp hj
      have hbd_y : |σ * y| ≤ 3 * Real.sqrt X := by
        rw [abs_mul, hσ_abs, one_mul]
        exact hΓ_bd y hy
      exact hSN10 X (σ * y) a₀ j hX ha₀ hj'.1 ((Nat.cast_le.mpr hj'.2).trans hb₀) hbd_y
    have hsum_y : (∑ y ∈ Γ, ∫ r in sn13I, mΓ y * G_inner j y r) ≤ Mtot * (C10 * X * Real.log X ^ 9) := by
      calc
        ∑ y ∈ Γ, ∫ r in sn13I, mΓ y * G_inner j y r
            = ∑ y ∈ Γ, mΓ y * ∫ r in sn13I, G_inner j y r :=
              sum_congr rfl fun y _ => integral_const_mul _ _
        _ ≤ ∑ y ∈ Γ, mΓ y * (C10 * X * Real.log X ^ 9) :=
            sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hys y hy) (hmΓ_pos y hy)
        _ = (∑ y ∈ Γ, mΓ y) * (C10 * X * Real.log X ^ 9) := by rw [← sum_mul]
        _ ≤ Mtot * (C10 * X * Real.log X ^ 9) :=
            mul_le_mul_of_nonneg_right hMtot (by positivity)
    exact (mul_le_mul_of_nonneg_left hsum_y hMtot0).trans_eq (by ring)
  calc
    (∑ i ∈ Icc a₀ b₀, |δ i|) * ∑ j ∈ Icc a₀ b₀, ∫ r in sn13I, |δ j| * (Mtot * ∑ y ∈ Γ, mΓ y * G_inner j y r)
        ≤ (∑ i ∈ Icc a₀ b₀, |δ i|) * ∑ j ∈ Icc a₀ b₀, |δ j| * (Mtot ^ 2 * (C10 * X * Real.log X ^ 9)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hterm_j) hδ_nn
    _ = (∑ i ∈ Icc a₀ b₀, |δ i|) ^ 2 * (Mtot ^ 2 * (C10 * X * Real.log X ^ 9)) := by
          rw [← sum_mul, ← mul_assoc, ← sq]
    _ ≤ (Mα / Real.sqrt X) ^ 2 * (Mtot ^ 2 * (C10 * X * Real.log X ^ 9)) := by
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ_nn hδ_sum 2) (by positivity)
    _ = C10 * Mα ^ 2 * Mtot ^ 2 * Real.log X ^ 9 := by
          rw [div_pow, Real.sq_sqrt hXp.le]
          field_simp [hXp.ne']

lemma sn13VarDivLinear {X : ℝ} (hx : 4 ≤ X) {a b : ℕ} (ha : X / 2 ≤ (a : ℝ)) (hab : a ≤ b)
    (α : ℕ → ℝ) {M : ℝ} (hM : |α b| + ∑ j ∈ Ico a b, |α j - α (j + 1)| ≤ M) :
    |(α b) ^ 2 / (b : ℝ)| + ∑ j ∈ Ico a b, |(α j) ^ 2 / (j : ℝ) - (α (j + 1)) ^ 2 / ((j + 1 : ℕ) : ℝ)| ≤
      (12 * M ^ 2) / X := by
  have hX : 0 < X := by linarith
  have hM0 : 0 ≤ M := le_trans (add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)) hM
  have hsq := sn13VarSq α hM
  have hb_pos : (0 : ℝ) < b := by linarith [ha.trans (Nat.cast_le.mpr hab)]
  have ha_pos : (0 : ℝ) < a := by linarith
  have hb_inv : ((b : ℝ))⁻¹ ≤ 2 / X := by
    rw [← one_div, div_le_div_iff₀ hb_pos hX]
    linarith [ha.trans (Nat.cast_le.mpr hab)]
  have ha_inv : ((a : ℝ))⁻¹ ≤ 2 / X := by
    rw [← one_div, div_le_div_iff₀ ha_pos hX]
    linarith
  have hterm1 : |(α b) ^ 2 / (b : ℝ)| ≤ |(α b) ^ 2| * (2 / X) := by
    rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hb_pos)]
    exact mul_le_mul_of_nonneg_left hb_inv (abs_nonneg _)
  have hterm2 : ∑ j ∈ Ico a b, |(α j) ^ 2 / (j : ℝ) - (α (j + 1)) ^ 2 / ((j + 1 : ℕ) : ℝ)| ≤
      (2 / X) * (∑ j ∈ Ico a b, |(α j) ^ 2 - (α (j + 1)) ^ 2|) +
      M ^ 2 * ∑ j ∈ Ico a b, (((j : ℝ))⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_Ico.mp hj
    have hj_pos : (0 : ℝ) < j := by linarith [ha.trans (Nat.cast_le.mpr hj'.1)]
    have hj1_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have hij : ((j : ℝ))⁻¹ ≤ 2 / X := by
      rw [← one_div, div_le_div_iff₀ hj_pos hX]
      linarith [ha.trans (Nat.cast_le.mpr hj'.1)]
    have hdiff_nn : 0 ≤ ((j : ℝ))⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹ := by
      rw [sub_nonneg]
      exact inv_anti₀ hj_pos (by exact_mod_cast Nat.le_succ j)
    have hαj1 : |(α (j + 1)) ^ 2| ≤ M ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((sn13PointLeVar α (mem_Icc.mpr ⟨by omega, hj'.2⟩)).trans hM) 2
    have heq : (α j) ^ 2 / (j : ℝ) - (α (j + 1)) ^ 2 / ((j + 1 : ℕ) : ℝ) =
        ((α j) ^ 2 - (α (j + 1)) ^ 2) * ((j : ℝ))⁻¹ +
        (α (j + 1)) ^ 2 * (((j : ℝ))⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hj_pos), abs_of_nonneg hdiff_nn]
    exact add_le_add (by rw [mul_comm (2 / X)]; exact mul_le_mul_of_nonneg_left hij (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hαj1 hdiff_nn)
  have htel : ∑ j ∈ Ico a b, (((j : ℝ))⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹) ≤ 2 / X := by
    have hs := sum_Ico_sub (fun j : ℕ => ((j : ℝ))⁻¹) hab
    have hneg : ∑ j ∈ Ico a b, (((j : ℝ))⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹) =
        -(∑ j ∈ Ico a b, (((j + 1 : ℕ) : ℝ)⁻¹ - ((j : ℝ))⁻¹)) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
    have heq : (∑ j ∈ Ico a b, (((j : ℝ))⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹)) = ((a : ℝ))⁻¹ - ((b : ℝ))⁻¹ := by
      linarith
    rw [heq]
    exact (sub_le_self _ (by positivity)).trans ha_inv
  calc
    |(α b) ^ 2 / (b : ℝ)| + ∑ j ∈ Ico a b, |(α j) ^ 2 / (j : ℝ) - (α (j + 1)) ^ 2 / ((j + 1 : ℕ) : ℝ)|
        ≤ |(α b) ^ 2| * (2 / X) +
          ((2 / X) * (∑ j ∈ Ico a b, |(α j) ^ 2 - (α (j + 1)) ^ 2|) + M ^ 2 * (2 / X)) := by
            exact add_le_add hterm1 (hterm2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left htel (sq_nonneg _))))
    _ = (2 / X) * (|(α b) ^ 2| + ∑ j ∈ Ico a b, |(α j) ^ 2 - (α (j + 1)) ^ 2|) + M ^ 2 * (2 / X) := by ring
    _ ≤ (2 / X) * (3 * M ^ 2) + M ^ 2 * (2 / X) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity)) le_rfl
    _ ≤ (12 * M ^ 2) / X := by
        have heq : 2 / X * (3 * M ^ 2) + M ^ 2 * (2 / X) = 8 * M ^ 2 / X := by ring
        rw [heq]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg M]) hX.le

lemma sn13ShellL2 (Z : sn13ZnZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {A B η X Mα : ℝ} {N a₀ b₀ k : ℕ} (hN : 100 ≤ N) (hX : X = (N : ℝ) / 2)
    (ha : 10 ≤ A) (hla : 12 ≤ Real.log A) (hab : A ≤ B) (hBN : B ≤ Real.sqrt (N : ℝ))
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hηX : 1 ≤ η * X)
    (ha₀ : X * (1 - η) ≤ (a₀ : ℝ)) (hab₀ : a₀ ≤ b₀) (hb₀ : (b₀ : ℝ) ≤ X * (1 + η))
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < sn13ZnM y)
    (c : ℝ → ℂ) (hc : ∀ y ∈ Γ, ‖c y‖ ≤ (sn13ZnM y : ℝ))
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (α : ℕ → ℝ) (hMα : |α b₀| + ∑ j ∈ Ico a₀ b₀, |α j - α (j + 1)| ≤ Mα) :
    let Γk := Γ.filter (fun y => (2 : ℝ) ^ k < y ∧ y ≤ (2 : ℝ) ^ (k + 1))
    let Ek : ℝ → ℂ := fun r => ∑ n ∈ Icc a₀ b₀,
      ((α n : ℂ) * ∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)) * sn13Er n r
    (∫ r in sn13I, ‖Ek r‖ ^ 2) ≤ 15000000 * Mα ^ 2 * (2 : ℝ) ^ k * Real.log (N : ℝ) ^ 3 := by
  intro Γk Ek
  have hMα0 : 0 ≤ Mα := le_trans (add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)) hMα
  have hXp : 4 ≤ X := by linarith [show (100 : ℝ) ≤ N by exact_mod_cast hN]
  have hBN' : B ≤ (N : ℝ) :=
    hBN.trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N)]⟩)
  have hlN : 12 ≤ Real.log (N : ℝ) := hla.trans (Real.log_le_log (by linarith) (hab.trans hBN'))
  by_cases hne : Γk.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have hy₀_mem := mem_filter.mp hy₀
    have h2k_lt_B : (2 : ℝ) ^ k < B := hy₀_mem.2.1.trans_le ((hg y₀).mp hy₀_mem.1).2.1
    have hB_le_3X : B ≤ 3 * Real.sqrt X := by
      have : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt X := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        linarith
      linarith
    have ha₀_half : X / 2 ≤ (a₀ : ℝ) := by nlinarith [hη1, ha₀]
    have hb₀_two : (b₀ : ℝ) ≤ 2 * X := by nlinarith [hη1, hb₀]
    have hParseval := sn13ParsevalZ (Icc a₀ b₀)
      (fun n => (α n : ℂ) * ∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ))
    change (∫ r in sn13I, ‖Ek r‖ ^ 2) = _ at hParseval
    rw [hParseval]
    have hexpand (n : ℕ) :
        ‖(α n : ℂ) * ∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)‖ ^ 2 =
        (((α n : ℂ) * ∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)) *
          star ((α n : ℂ) * ∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ))).re := by
      rw [show ∀ z : ℂ, star z = starRingEnd ℂ z from fun _ => rfl, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hre_sum : (∑ n ∈ Icc a₀ b₀,
        ‖(α n : ℂ) * ∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)‖ ^ 2) ≤
        ‖∑ y ∈ Γk, ∑ z ∈ Γk, c y * star (c z) *
          ∑ n ∈ Icc a₀ b₀, (((α n) ^ 2 / (n : ℝ) : ℝ) : ℂ) * sn13P (σ * (y - z)) ((n : ℝ) / X)‖ := by
      have heq_alg : (∑ n ∈ Icc a₀ b₀,
          (((α n : ℂ) * ∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)) *
            star ((α n : ℂ) * ∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)))) =
          ∑ y ∈ Γk, ∑ z ∈ Γk, c y * star (c z) *
            ∑ n ∈ Icc a₀ b₀, (((α n) ^ 2 / (n : ℝ) : ℝ) : ℂ) * sn13P (σ * (y - z)) ((n : ℝ) / X) := by
        have hstep (n : ℕ) (hn : n ∈ Icc a₀ b₀) :
            (((α n : ℂ) * ∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)) *
              star ((α n : ℂ) * ∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ))) =
            ∑ y ∈ Γk, ∑ z ∈ Γk, c y * star (c z) *
              ((((α n) ^ 2 / (n : ℝ) : ℝ) : ℂ) * sn13P (σ * (y - z)) ((n : ℝ) / X)) := by
          have hn0 : (0 : ℝ) < n := by linarith [ha₀_half.trans (Nat.cast_le.mpr (mem_Icc.mp hn).1)]
          have hdiv_out :
              ((α n : ℂ) * ∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)) =
              (α n : ℂ) * (∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X)) / (Real.sqrt n : ℂ) := by
            rw [← sum_div, mul_div_assoc']
          have hstar_prod :
              star ((α n : ℂ) * (∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X)) / (Real.sqrt n : ℂ)) =
              (α n : ℂ) * (∑ z ∈ Γk, star (c z) * sn13P (-(σ * z)) ((n : ℝ) / X)) / (Real.sqrt n : ℂ) := by
            rw [show ∀ q : ℂ, star q = starRingEnd ℂ q from fun _ => rfl]
            simp only [map_div₀, map_mul, map_sum, Complex.conj_ofReal]
            refine congrArg (fun S => (α n : ℂ) * S / (Real.sqrt n : ℂ))
              (Finset.sum_congr (rfl : Γk = Γk) fun z _ => ?_)
            congr 1
            unfold sn13P
            rw [← Complex.exp_conj]
            congr 1
            simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
            push_cast; ring
          rw [hdiv_out, hstar_prod]
          have hsum_sq : (∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X)) *
              (∑ z ∈ Γk, star (c z) * sn13P (-(σ * z)) ((n : ℝ) / X)) =
              ∑ y ∈ Γk, ∑ z ∈ Γk, c y * star (c z) * sn13P (σ * (y - z)) ((n : ℝ) / X) := by
            rw [sum_mul]
            refine sum_congr rfl fun y _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun z _ => ?_
            have hmulP : sn13P (σ * y) ((n : ℝ) / X) * sn13P (-(σ * z)) ((n : ℝ) / X) =
                sn13P (σ * (y - z)) ((n : ℝ) / X) := by
              unfold sn13P
              rw [← Complex.exp_add]
              congr 1; push_cast; ring
            calc
              (c y * sn13P (σ * y) ((n : ℝ) / X)) * (star (c z) * sn13P (-(σ * z)) ((n : ℝ) / X))
                  = c y * star (c z) * (sn13P (σ * y) ((n : ℝ) / X) * sn13P (-(σ * z)) ((n : ℝ) / X)) := by ring
              _ = c y * star (c z) * sn13P (σ * (y - z)) ((n : ℝ) / X) := by rw [hmulP]
          have hsqrt : ((Real.sqrt n : ℝ) : ℂ) * ((Real.sqrt n : ℝ) : ℂ) = (n : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hn0.le, Complex.ofReal_natCast]
          calc
            ((α n : ℂ) * (∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X)) / (Real.sqrt n : ℂ)) *
                ((α n : ℂ) * (∑ z ∈ Γk, star (c z) * sn13P (-(σ * z)) ((n : ℝ) / X)) / (Real.sqrt n : ℂ))
                = ((α n : ℂ) ^ 2 * ((∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X)) *
                    (∑ z ∈ Γk, star (c z) * sn13P (-(σ * z)) ((n : ℝ) / X)))) /
                    ((Real.sqrt n : ℂ) * (Real.sqrt n : ℂ)) := by ring
            _ = ((α n : ℂ) ^ 2 / (n : ℂ)) * ((∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X)) *
                    (∑ z ∈ Γk, star (c z) * sn13P (-(σ * z)) ((n : ℝ) / X))) := by
                  rw [hsqrt]; ring
            _ = (((α n) ^ 2 / (n : ℝ) : ℝ) : ℂ) *
                  ∑ y ∈ Γk, ∑ z ∈ Γk, c y * star (c z) * sn13P (σ * (y - z)) ((n : ℝ) / X) := by
                  rw [hsum_sq]; push_cast; rfl
            _ = ∑ y ∈ Γk, ∑ z ∈ Γk, c y * star (c z) *
                  ((((α n) ^ 2 / (n : ℝ) : ℝ) : ℂ) * sn13P (σ * (y - z)) ((n : ℝ) / X)) := by
                  rw [mul_sum]
                  refine sum_congr rfl fun y _ => ?_
                  rw [mul_sum]
                  refine sum_congr rfl fun z _ => by ring
        rw [sum_congr rfl hstep, sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [← mul_sum]
      calc
        ∑ n ∈ Icc a₀ b₀, ‖(α n : ℂ) * ∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)‖ ^ 2
            = (∑ n ∈ Icc a₀ b₀,
                (((α n : ℂ) * ∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)) *
                  star ((α n : ℂ) * ∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)))).re := by
              simp only [hexpand, Complex.re_sum]
        _ = (∑ y ∈ Γk, ∑ z ∈ Γk, c y * star (c z) *
              ∑ n ∈ Icc a₀ b₀, (((α n) ^ 2 / (n : ℝ) : ℝ) : ℂ) * sn13P (σ * (y - z)) ((n : ℝ) / X)).re := by
              rw [heq_alg]
        _ ≤ ‖∑ y ∈ Γk, ∑ z ∈ Γk, c y * star (c z) *
              ∑ n ∈ Icc a₀ b₀, (((α n) ^ 2 / (n : ℝ) : ℝ) : ℂ) * sn13P (σ * (y - z)) ((n : ℝ) / X)‖ :=
            Complex.re_le_norm _
    have hinner (y z : ℝ) (hy : y ∈ Γk) (hz : z ∈ Γk) :
        ‖∑ n ∈ Icc a₀ b₀, (((α n) ^ 2 / (n : ℝ) : ℝ) : ℂ) * sn13P (σ * (y - z)) ((n : ℝ) / X)‖ ≤
          Mα ^ 2 * (if |y - z| ≤ 1 / η then 6 * η else 912 / |y - z|) := by
      by_cases hclose : |y - z| ≤ 1 / η
      · rw [ite_eq_left hclose]
        refine (norm_sum_le _ _).trans ?_
        have hterm (n : ℕ) (hn : n ∈ Icc a₀ b₀) :
            ‖(((α n) ^ 2 / (n : ℝ) : ℝ) : ℂ) * sn13P (σ * (y - z)) ((n : ℝ) / X)‖ ≤ 2 * Mα ^ 2 / X := by
          have hna : X / 2 ≤ (n : ℝ) := ha₀_half.trans (Nat.cast_le.mpr (mem_Icc.mp hn).1)
          have hαn : |α n| ≤ Mα := (sn13PointLeVar α hn).trans hMα
          rw [norm_mul, sn13Pn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow,
            abs_of_pos (show (0 : ℝ) < n by linarith)]
          rw [div_le_div_iff₀ (by linarith) (by linarith : 0 < X)]
          nlinarith [pow_le_pow_left₀ (abs_nonneg _) hαn 2]
        refine (sum_le_sum hterm).trans ?_
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hcard : ((b₀ + 1 - a₀ : ℕ) : ℝ) ≤ 3 * η * X := by
          have hb_sub : (b₀ : ℝ) - (a₀ : ℝ) ≤ 2 * η * X := by linarith
          have hsub_le : ((b₀ + 1 - a₀ : ℕ) : ℝ) = (b₀ : ℝ) - (a₀ : ℝ) + 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          linarith
        calc
          ((b₀ + 1 - a₀ : ℕ) : ℝ) * (2 * Mα ^ 2 / X) ≤ (3 * η * X) * (2 * Mα ^ 2 / X) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = Mα ^ 2 * (6 * η) := by field_simp [show X ≠ 0 by linarith]; ring
      · rw [ite_eq_right hclose]
        have hdiff_ne : y - z ≠ 0 := by
          intro he
          apply hclose
          rw [he, abs_zero]
          positivity
        have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
        have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
        have hσu_ne : σ * (y - z) ≠ 0 := mul_ne_zero hσ_ne hdiff_ne
        have hy_mem := mem_filter.mp hy
        have hz_mem := mem_filter.mp hz
        have hdiff_bd : |y - z| ≤ (2 : ℝ) ^ k := by
          have h1 := hy_mem.2.1
          have h2 := hy_mem.2.2
          have h3 := hz_mem.2.1
          have h4 := hz_mem.2.2
          have : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
          rw [abs_le]
          constructor <;> linarith
        have hσu_bd : |σ * (y - z)| ≤ 3 * Real.sqrt X := by
          rw [abs_mul, hσ_abs, one_mul]
          exact hdiff_bd.trans (h2k_lt_B.le.trans hB_le_3X)
        have hC : 0 ≤ 76 * X / |y - z| := by positivity
        have habel := sn13AbelVar hab₀ (fun n => (α n) ^ 2 / (n : ℝ))
          (fun n => sn13P (σ * (y - z)) ((n : ℝ) / X)) hC (fun j hj hj' => by
            have hw := sn13WaveSum hXp hσu_ne hσu_bd ha₀_half hj ((Nat.cast_le.mpr hj').trans hb₀_two)
            rwa [abs_mul, hσ_abs, one_mul] at hw)
        have hvar := sn13VarDivLinear hXp ha₀_half hab₀ α hMα
        refine habel.trans ((mul_le_mul_of_nonneg_right hvar hC).trans_eq ?_)
        field_simp [show X ≠ 0 by linarith, abs_ne_zero.mpr hdiff_ne]
        ring
    have hΓk_sub : Γk ⊆ Γ := filter_subset _ _
    have hcnt_k : (∑ y ∈ Γk, (sn13ZnM y : ℝ)) ≤ 12 * (2 : ℝ) ^ k * Real.log (N : ℝ) := by
      have hlen : 1 ≤ (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ k := by
        have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have : (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ k = (2 : ℝ) ^ k := by ring
        linarith
      exact (sn13IntervalMult Z rh Γ ha hla hab hBN' hg hlen).trans_eq (by ring)
    refine hre_sum.trans ((norm_sum_le _ _).trans ?_)
    calc
      ∑ y ∈ Γk, ‖∑ z ∈ Γk, c y * star (c z) *
          ∑ n ∈ Icc a₀ b₀, (((α n) ^ 2 / (n : ℝ) : ℝ) : ℂ) * sn13P (σ * (y - z)) ((n : ℝ) / X)‖
          ≤ ∑ y ∈ Γk, ∑ z ∈ Γk, ‖c y‖ * ‖c z‖ *
            (Mα ^ 2 * (if |y - z| ≤ 1 / η then 6 * η else 912 / |y - z|)) := by
            refine sum_le_sum fun y hy => (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
            simp only [norm_mul, norm_star]
            exact mul_le_mul_of_nonneg_left (hinner y z hy hz) (by positivity)
      _ ≤ ∑ y ∈ Γk, (sn13ZnM y : ℝ) * (Mα ^ 2 * (90000 * Real.log (N : ℝ) ^ 2)) := by
            refine sum_le_sum fun y hy => ?_
            calc
              ∑ z ∈ Γk, ‖c y‖ * ‖c z‖ * (Mα ^ 2 * (if |y - z| ≤ 1 / η then 6 * η else 912 / |y - z|))
                  ≤ ∑ z ∈ Γk, (sn13ZnM y : ℝ) * (Mα ^ 2 * ((sn13ZnM z : ℝ) *
                      (if |y - z| ≤ 1 / η then 6 * η else 912 / |y - z|))) := by
                    refine sum_le_sum fun z hz => ?_
                    have hcy := hc y (hΓk_sub hy)
                    have hcz := hc z (hΓk_sub hz)
                    have hif : 0 ≤ (if |y - z| ≤ 1 / η then 6 * η else 912 / |y - z|) := by
                      split_ifs <;> positivity
                    calc
                      ‖c y‖ * ‖c z‖ * (Mα ^ 2 * (if |y - z| ≤ 1 / η then 6 * η else 912 / |y - z|))
                          ≤ (sn13ZnM y : ℝ) * (sn13ZnM z : ℝ) *
                            (Mα ^ 2 * (if |y - z| ≤ 1 / η then 6 * η else 912 / |y - z|)) := by
                            exact mul_le_mul_of_nonneg_right
                              (mul_le_mul hcy hcz (norm_nonneg _) (Nat.cast_nonneg _)) (by positivity)
                      _ = (sn13ZnM y : ℝ) * (Mα ^ 2 * ((sn13ZnM z : ℝ) *
                            (if |y - z| ≤ 1 / η then 6 * η else 912 / |y - z|))) := by ring
              _ = (sn13ZnM y : ℝ) * (Mα ^ 2 * ∑ z ∈ Γk, (sn13ZnM z : ℝ) *
                    (if |y - z| ≤ 1 / η then 6 * η else 912 / |y - z|)) := by
                    rw [← mul_sum, ← mul_sum]
              _ ≤ (sn13ZnM y : ℝ) * (Mα ^ 2 * (90000 * Real.log (N : ℝ) ^ 2)) := by
                    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
                      (Nat.cast_nonneg _)
                    exact sn13ShellPairSum Z rh Γ hN ha hla hab hBN' hη0 (hη1.trans (by norm_num)) hg hΓk_sub (hΓk_sub hy)
      _ = (∑ y ∈ Γk, (sn13ZnM y : ℝ)) * (Mα ^ 2 * (90000 * Real.log (N : ℝ) ^ 2)) := by
            rw [← sum_mul]
      _ ≤ (12 * (2 : ℝ) ^ k * Real.log (N : ℝ)) * (Mα ^ 2 * (90000 * Real.log (N : ℝ) ^ 2)) := by
            exact mul_le_mul_of_nonneg_right hcnt_k (by positivity)
      _ ≤ 15000000 * Mα ^ 2 * (2 : ℝ) ^ k * Real.log (N : ℝ) ^ 3 := by
            nlinarith [show 0 ≤ Mα ^ 2 * (2 : ℝ) ^ k * Real.log (N : ℝ) ^ 3 by positivity]
  · have h_empty : Γk = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have h0 : Ek = 0 := by funext r; simp [Ek, h_empty]
    rw [h0]
    simp only [Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0), integral_zero]
    positivity

lemma sn13ShellWeightedL2 (Z : sn13ZnZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {A B η X Mα : ℝ} {N a₀ b₀ k : ℕ} (hN : 200 ≤ N) (hX : X = (N : ℝ) / 2)
    (ha : 10 ≤ A) (hla : 12 ≤ Real.log A) (hab : A ≤ B) (hBN : B ≤ Real.sqrt (N : ℝ))
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hηX : 1 ≤ η * X)
    (ha₀ : X * (1 - η) ≤ (a₀ : ℝ)) (hab₀ : a₀ ≤ b₀) (hb₀ : (b₀ : ℝ) ≤ X * (1 + η))
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < sn13ZnM y)
    (c : ℝ → ℂ) (hc : ∀ y ∈ Γ, ‖c y‖ ≤ (sn13ZnM y : ℝ))
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (α : ℕ → ℝ) (hMα : |α b₀| + ∑ j ∈ Ico a₀ b₀, |α j - α (j + 1)| ≤ Mα) :
    let Γk := Γ.filter (fun y => (2 : ℝ) ^ k < y ∧ y ≤ (2 : ℝ) ^ (k + 1))
    let Ek : ℝ → ℂ := fun r => ∑ n ∈ Icc a₀ b₀,
      ((α n : ℂ) * ∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)) * sn13Er n r
    (∫ r in sn13I, ‖Ek r‖ ^ 2 * sn13W X r) ≤ 3000000000 * Mα ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 3 := by
  intro Γk Ek
  have hMα0 : 0 ≤ Mα := le_trans (add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)) hMα
  have hX100 : 100 ≤ X := by linarith [show (200 : ℝ) ≤ N by exact_mod_cast hN]
  have hXp : 4 ≤ X := by linarith
  have hBN' : B ≤ (N : ℝ) :=
    hBN.trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N)]⟩)
  have hlN : 12 ≤ Real.log (N : ℝ) := hla.trans (Real.log_le_log (by linarith) (hab.trans hBN'))
  have hlogX_le : Real.log X ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by linarith) (by linarith [show (0 : ℝ) ≤ N by positivity])
  by_cases hne : Γk.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have hy₀_mem := mem_filter.mp hy₀
    have h2k_lt_B : (2 : ℝ) ^ k < B := hy₀_mem.2.1.trans_le ((hg y₀).mp hy₀_mem.1).2.1
    have hy_le_2X (y : ℝ) (hy : y ∈ Γk) : y ≤ Real.sqrt (2 * X) := by
      have hyB : y ≤ B := ((hg y).mp (mem_filter.mp hy).1).2.1
      calc
        y ≤ B := hyB
        _ ≤ Real.sqrt (N : ℝ) := hBN
        _ = Real.sqrt (2 * X) := by rw [hX]; ring_nf
    have ha₀_half : X / 2 ≤ (a₀ : ℝ) := by nlinarith [hη1, ha₀]
    have hb₀_two : (b₀ : ℝ) ≤ 2 * X := by nlinarith [hη1, hb₀]
    have hΓk_sub : Γk ⊆ Γ := filter_subset _ _
    have hcnt_k : (∑ y ∈ Γk, (sn13ZnM y : ℝ)) ≤ 12 * (2 : ℝ) ^ k * Real.log (N : ℝ) := by
      have hlen : 1 ≤ (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ k := by
        have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have : (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ k = (2 : ℝ) ^ k := by ring
        linarith
      exact (sn13IntervalMult Z rh Γ ha hla hab hBN' hg hlen).trans_eq (by ring)
    have hL2 := sn13ShellL2 (k := k) Z rh Γ (by omega : 100 ≤ N) hX ha hla hab hBN hη0 hη1 hηX ha₀ hab₀ hb₀ hg c hc σ hσ α hMα
    dsimp only at hL2
    let Y := (2 : ℝ) ^ k
    have hY0 : 0 < Y := by positivity
    have hNonStat (r : ℝ) (hrI : r ∈ sn13I)
        (hns : |r| < Y / (16 * Real.pi * X) ∨ 16 * Y / (Real.pi * X) < |r|) :
        ‖Ek r‖ ≤ 20160 * Mα * Real.sqrt X * Real.log (N : ℝ) := by
      have hEk_swap : Ek r = ∑ y ∈ Γk, c y * ∑ n ∈ Icc a₀ b₀,
          ((α n / Real.sqrt n : ℝ) : ℂ) * sn13E (σ * y * Real.log ((n : ℝ) / X) + 2 * Real.pi * (n : ℝ) * r) := by
        unfold Ek
        have h1 : ∀ n ∈ Icc a₀ b₀, ((α n : ℂ) * ∑ y ∈ Γk, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)) * sn13Er n r =
            ∑ y ∈ Γk, c y * (((α n / Real.sqrt n : ℝ) : ℂ) *
              sn13E (σ * y * Real.log ((n : ℝ) / X) + 2 * Real.pi * (n : ℝ) * r)) := by
          intro n _
          rw [mul_sum, sum_mul]
          refine sum_congr rfl fun y _ => ?_
          have hE_prod : sn13P (σ * y) ((n : ℝ) / X) * sn13Er n r =
              sn13E (σ * y * Real.log ((n : ℝ) / X) + 2 * Real.pi * (n : ℝ) * r) := by
            unfold sn13P sn13Er sn13E
            rw [← Complex.exp_add]
            congr 1; push_cast; ring
          rw [← hE_prod]
          push_cast; ring
        rw [sum_congr rfl h1, sum_comm]
        exact sum_congr rfl fun y _ => (mul_sum _ _ _).symm
      rw [hEk_swap]
      refine (norm_sum_le _ _).trans ?_
      have hterm (y : ℝ) (hy : y ∈ Γk) :
          ‖c y * ∑ n ∈ Icc a₀ b₀, ((α n / Real.sqrt n : ℝ) : ℂ) *
              sn13E (σ * y * Real.log ((n : ℝ) / X) + 2 * Real.pi * (n : ℝ) * r)‖ ≤
            (sn13ZnM y : ℝ) * (1680 * Mα * Real.sqrt X / Y) := by
        rw [norm_mul]
        have hy_mem := mem_filter.mp hy
        have hbd := sn13NonStatWeighted hX100 hY0 hy_mem.2.1 (by
          show y ≤ 2 * Y
          calc
            y ≤ (2 : ℝ) ^ (k + 1) := hy_mem.2.2
            _ = 2 * Y := by unfold Y; ring)
          (hy_le_2X y hy) hσ (abs_le.mpr hrI) hns ha₀_half hab₀ hb₀_two α hMα
        exact mul_le_mul (hc y (hΓk_sub hy)) hbd (norm_nonneg _) (Nat.cast_nonneg _)
      refine (sum_le_sum hterm).trans ?_
      rw [← sum_mul]
      calc
        (∑ y ∈ Γk, (sn13ZnM y : ℝ)) * (1680 * Mα * Real.sqrt X / Y)
            ≤ (12 * Y * Real.log (N : ℝ)) * (1680 * Mα * Real.sqrt X / Y) :=
              mul_le_mul_of_nonneg_right hcnt_k (by positivity)
        _ = 20160 * Mα * Real.sqrt X * Real.log (N : ℝ) := by
              field_simp [hY0.ne']
              ring
    have hpt (r : ℝ) (hrI : r ∈ sn13I) :
        ‖Ek r‖ ^ 2 * sn13W X r ≤
          ‖Ek r‖ ^ 2 * (16 * Real.pi * X / Y) +
          (20160 * Mα * Real.sqrt X * Real.log (N : ℝ)) ^ 2 * sn13W X r := by
      by_cases hband : Y / (16 * Real.pi * X) ≤ |r| ∧ |r| ≤ 16 * Y / (Real.pi * X)
      · have hr0 : r ≠ 0 := by
          intro hz
          have : Y / (16 * Real.pi * X) ≤ 0 := by simpa [hz] using hband.1
          linarith [show 0 < Y / (16 * Real.pi * X) by positivity]
        have hW : sn13W X r ≤ 16 * Real.pi * X / Y := by
          unfold sn13W
          rw [ite_eq_right hr0]
          refine (min_le_right _ _).trans ?_
          rw [div_le_div_iff₀ (abs_pos.mpr hr0) hY0]
          have := (div_le_iff₀ (by positivity : 0 < 16 * Real.pi * X)).mp hband.1
          linarith
        have h1 := mul_le_mul_of_nonneg_left hW (sq_nonneg ‖Ek r‖)
        have h2 : 0 ≤ (20160 * Mα * Real.sqrt X * Real.log (N : ℝ)) ^ 2 * sn13W X r :=
          mul_nonneg (sq_nonneg _) (sn13W0 hXp r).1
        linarith
      · have hns : |r| < Y / (16 * Real.pi * X) ∨ 16 * Y / (Real.pi * X) < |r| := by
          by_cases h1 : |r| < Y / (16 * Real.pi * X)
          · exact Or.inl h1
          · exact Or.inr (lt_of_not_ge fun h2 => hband ⟨not_lt.mp h1, h2⟩)
        have hns_bd := hNonStat r hrI hns
        have hsq : ‖Ek r‖ ^ 2 ≤ (20160 * Mα * Real.sqrt X * Real.log (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hns_bd 2
        have h1 := mul_le_mul_of_nonneg_right hsq (sn13W0 hXp r).1
        have h2 : 0 ≤ ‖Ek r‖ ^ 2 * (16 * Real.pi * X / Y) := by positivity
        linarith
    have hEkc : Continuous Ek := by
      unfold Ek
      exact continuous_finsetSum _ fun _ _ => continuous_const.mul (sn13Erc _)
    have hintL : IntegrableOn (fun r => ‖Ek r‖ ^ 2 * sn13W X r) sn13I := sn13Wint hXp Ek hEkc
    have hintR1 : IntegrableOn (fun r => ‖Ek r‖ ^ 2 * (16 * Real.pi * X / Y)) sn13I :=
      ((hEkc.norm.pow 2).mul continuous_const).continuousOn.integrableOn_Icc
    have hintR2 : IntegrableOn (fun r => (20160 * Mα * Real.sqrt X * Real.log (N : ℝ)) ^ 2 * sn13W X r) sn13I := by
      have hi := (sn13Wint hXp (fun _ => (1 : ℂ)) continuous_const).const_mul
        ((20160 * Mα * Real.sqrt X * Real.log (N : ℝ)) ^ 2)
      simp only [norm_one, one_pow, one_mul] at hi
      exact hi
    have hintR := hintR1.add hintR2
    refine (integral_mono_ae hintL hintR ?_).trans ?_
    · filter_upwards [ae_restrict_mem (s := sn13I) measurableSet_Icc] with r hr
      exact hpt r hr
    simp only [Pi.add_apply]
    rw [integral_add hintR1 hintR2, integral_mul_const, integral_const_mul]
    have hterm1 : (∫ r in sn13I, ‖Ek r‖ ^ 2) * (16 * Real.pi * X / Y) ≤
        1000000000 * Mα ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 3 := by
      calc
        (∫ r in sn13I, ‖Ek r‖ ^ 2) * (16 * Real.pi * X / Y)
            ≤ (15000000 * Mα ^ 2 * Y * Real.log (N : ℝ) ^ 3) * (16 * Real.pi * X / Y) :=
              mul_le_mul_of_nonneg_right hL2 (by positivity)
        _ = 240000000 * Real.pi * Mα ^ 2 * X * Real.log (N : ℝ) ^ 3 := by
              field_simp [hY0.ne']; ring
        _ ≤ 240000000 * 4 * Mα ^ 2 * X * Real.log (N : ℝ) ^ 3 := by
              nlinarith [Real.pi_le_four, show 0 ≤ Mα ^ 2 * X * Real.log (N : ℝ) ^ 3 by positivity]
        _ ≤ 1000000000 * Mα ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 3 := by
              have hXN : X ≤ (N : ℝ) := by rw [hX]; linarith [show (0 : ℝ) ≤ N by positivity]
              nlinarith [show 0 ≤ Mα ^ 2 * Real.log (N : ℝ) ^ 3 by positivity]
    have hW_le := sn13WIntLe hXp
    have hterm2 : (20160 * Mα * Real.sqrt X * Real.log (N : ℝ)) ^ 2 * ∫ r in sn13I, sn13W X r ≤
        2000000000 * Mα ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 3 := by
      have hsqX : Real.sqrt X ^ 2 = X := Real.sq_sqrt (by linarith)
      calc
        (20160 * Mα * Real.sqrt X * Real.log (N : ℝ)) ^ 2 * ∫ r in sn13I, sn13W X r
            ≤ (20160 * Mα * Real.sqrt X * Real.log (N : ℝ)) ^ 2 * (4 * Real.log X) :=
              mul_le_mul_of_nonneg_left hW_le (sq_nonneg _)
        _ ≤ (20160 ^ 2 * Mα ^ 2 * X * Real.log (N : ℝ) ^ 2) * (4 * Real.log (N : ℝ)) := by
              rw [show (20160 * Mα * Real.sqrt X * Real.log (N : ℝ)) ^ 2 =
                  20160 ^ 2 * Mα ^ 2 * (Real.sqrt X ^ 2) * Real.log (N : ℝ) ^ 2 by ring, hsqX]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogX_le (by norm_num)) (by positivity)
        _ = (4 * 20160 ^ 2) * Mα ^ 2 * X * Real.log (N : ℝ) ^ 3 := by ring
        _ ≤ 2000000000 * Mα ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 3 := by
              have hXN : X ≤ (N : ℝ) := by rw [hX]; linarith [show (0 : ℝ) ≤ N by positivity]
              have hconst : (4 * 20160 ^ 2 : ℝ) ≤ 2000000000 := by norm_num
              nlinarith [show 0 ≤ Mα ^ 2 * Real.log (N : ℝ) ^ 3 by positivity]
    linarith
  · have h_empty : Γk = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have h0 : Ek = 0 := by funext r; simp [Ek, h_empty]
    rw [h0]
    simp only [Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, integral_zero]
    positivity

lemma sn13TermEnergy (Z : sn13ZnZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {C10 A B η X Mα : ℝ} {N : ℕ} (hC10 : 0 < C10) (hSN10 : sn13SN10Hyp C10)
    (hN : 200 ≤ N) (hX : X = (N : ℝ) / 2)
    (ha : 10 ≤ A) (hla : 12 ≤ Real.log A) (hab : A ≤ B) (hBN : B ≤ Real.sqrt (N : ℝ))
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hηX : 1 ≤ η * X)
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < sn13ZnM y)
    (hcap : ((∑ y ∈ Γ, sn13ZnM y : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) / 4)
    (I : Finset ℕ) (hI : I = (Icc 1 N).filter (fun n : ℕ => X * (1 - η) ≤ (n : ℝ) ∧ (n : ℝ) ≤ X * (1 + η)))
    (a₀ b₀ : ℕ) (hIeq : I = Icc a₀ b₀) (ha₀ : X * (1 - η) ≤ (a₀ : ℝ)) (hab₀ : a₀ ≤ b₀)
    (hb₀ : (b₀ : ℝ) ≤ X * (1 + η))
    (c : ℝ → ℂ) (hc : ∀ y ∈ Γ, ‖c y‖ ≤ (sn13ZnM y : ℝ))
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (α : ℕ → ℝ) (hMα : |α b₀| + ∑ j ∈ Ico a₀ b₀, |α j - α (j + 1)| ≤ Mα) :
    let f : ℕ → ℂ := fun n => (α n : ℂ) * ∑ y ∈ Γ, c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)
    (∫ r in sn13I, ‖sn13Z I (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * f n) r‖ ^ 2 * sn13W X r) ≤
      (2 * C10 + 10 ^ 12) * Mα ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 9 := by
  intro f
  have hMα0 : 0 ≤ Mα := le_trans (add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)) hMα
  have hXp : 4 ≤ X := by linarith [show (200 : ℝ) ≤ N by exact_mod_cast hN]
  have hBN' : B ≤ (N : ℝ) :=
    hBN.trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N)]⟩)
  have hlN : 12 ≤ Real.log (N : ℝ) := hla.trans (Real.log_le_log (by linarith) (hab.trans hBN'))
  have hlogX_le : Real.log X ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by linarith) (by linarith [show (0 : ℝ) ≤ N by positivity])
  let Zlam : ℝ → ℂ := fun r =>
    ∑ n ∈ Icc a₀ b₀, ((ArithmeticFunction.vonMangoldt n - 1 : ℝ) : ℂ) * f n * sn13Er n r
  let m := Nat.log 2 N + 1
  let Ek (k : ℕ) (r : ℝ) : ℂ := ∑ n ∈ Icc a₀ b₀,
    ((α n : ℂ) * ∑ y ∈ Γ.filter (fun y => (2 : ℝ) ^ k < y ∧ y ≤ (2 : ℝ) ^ (k + 1)),
      c y * sn13P (σ * y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)) * sn13Er n r
  let Zone : ℝ → ℂ := fun r => ∑ k ∈ range m, Ek k r
  have hpart : ∀ r : ℝ, sn13Z I (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * f n) r =
      Zlam r + Zone r := by
    intro r
    have hΓ_cov : Γ ⊆ (range m).biUnion (fun k => Γ.filter (fun y => (2 : ℝ) ^ k < y ∧ y ≤ (2 : ℝ) ^ (k + 1))) := by
      intro y hy
      have hyAB := (hg y).mp hy
      have hy1 : 1 < y := by linarith
      have hm_pow : (N : ℝ) ≤ (2 : ℝ) ^ m := by
        have hlt : N < 2 ^ m := Nat.lt_pow_succ_log_self (by norm_num) N
        exact_mod_cast hlt.le
      obtain ⟨k, hk, h1, h2⟩ := sn13DyadicSplit m y hy1 (hyAB.2.1.trans (hBN'.trans hm_pow))
      exact mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_filter.mpr ⟨hy, h1, h2⟩⟩
    have hΓ_disj : ∀ i ∈ range m, ∀ j ∈ range m, i ≠ j →
        Disjoint (Γ.filter (fun y => (2 : ℝ) ^ i < y ∧ y ≤ (2 : ℝ) ^ (i + 1)))
                 (Γ.filter (fun y => (2 : ℝ) ^ j < y ∧ y ≤ (2 : ℝ) ^ (j + 1))) := by
      intro i _ j _ hij
      rw [Finset.disjoint_left]
      intro y hyi hyj
      obtain ⟨_, hi1, hi2⟩ := mem_filter.mp hyi
      obtain ⟨_, hj1, hj2⟩ := mem_filter.mp hyj
      rcases lt_or_gt_of_ne hij with h | h
      · have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      · have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
    have hΓ_eq : Γ = (range m).biUnion (fun k => Γ.filter (fun y => (2 : ℝ) ^ k < y ∧ y ≤ (2 : ℝ) ^ (k + 1))) :=
      Subset.antisymm hΓ_cov (biUnion_subset.mpr fun _ _ => filter_subset _ _)
    have hZone_eq : Zone r = ∑ n ∈ Icc a₀ b₀, f n * sn13Er n r := by
      unfold Zone Ek
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [← sum_mul]
      congr 1
      unfold f
      simp_rw [← mul_sum, ← sum_div]
      congr 1; congr 1
      conv_rhs => rw [hΓ_eq]
      exact (sum_biUnion hΓ_disj).symm
    rw [hZone_eq, hIeq]
    unfold sn13Z Zlam
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hZlam_bd : (∫ r in sn13I, ‖Zlam r‖ ^ 2 * sn13W X r) ≤
      C10 * Mα ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 9 := by
    have hΓ_bd : ∀ y ∈ Γ, |y| ≤ 3 * Real.sqrt X := by
      intro y hy
      have hyAB := (hg y).mp hy
      have hy_pos : 0 < y := by linarith
      rw [abs_of_pos hy_pos]
      have : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt X := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        linarith
      linarith [hyAB.2.1]
    have hsum_m : ∑ y ∈ Γ, (sn13ZnM y : ℝ) ≤ Real.sqrt (N : ℝ) / 4 := by
      rw [← Nat.cast_sum]
      exact hcap
    have hW := sn13WeightedL2_SN10 hC10 hSN10 (by omega : 100 ≤ N) hXp (by nlinarith [hη1, ha₀]) hab₀
      (by nlinarith [hη1, hb₀]) Γ (fun y => (sn13ZnM y : ℝ)) (fun _ _ => Nat.cast_nonneg _) hsum_m hΓ_bd c hc σ hσ α hMα
    refine hW.trans ?_
    have hMtot_sq : (Real.sqrt (N : ℝ) / 4) ^ 2 ≤ (N : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      linarith [show (0 : ℝ) ≤ N by positivity]
    have hlog9 : Real.log X ^ 9 ≤ Real.log (N : ℝ) ^ 9 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogX_le 9
    exact mul_le_mul (mul_le_mul_of_nonneg_left hMtot_sq (by positivity)) hlog9
      (pow_nonneg (Real.log_nonneg (by linarith)) 9) (by positivity)
  have hm_le : (m : ℝ) ≤ 3 * Real.log (N : ℝ) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog2_N : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 N) hpow
      rwa [Real.log_pow] at h
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlog_nat : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
    have hm_eq : (m : ℝ) = (Nat.log 2 N : ℝ) + 1 := by simp [m]
    linarith
  have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hZone_bd : (∫ r in sn13I, ‖Zone r‖ ^ 2 * sn13W X r) ≤
      (10 ^ 12 / 2 : ℝ) * Mα ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 9 := by
    have hEk_c (k : ℕ) : Continuous (Ek k) := by
      unfold Ek
      exact continuous_finsetSum _ fun _ _ => continuous_const.mul (sn13Erc _)
    have hZone_c : Continuous Zone := continuous_finsetSum _ fun k _ => hEk_c k
    have hintL : IntegrableOn (fun r => ‖Zone r‖ ^ 2 * sn13W X r) sn13I := sn13Wint hXp Zone hZone_c
    have hint_k (k : ℕ) : IntegrableOn (fun r => (m : ℝ) * (‖Ek k r‖ ^ 2 * sn13W X r)) sn13I :=
      (sn13Wint hXp (Ek k) (hEk_c k)).const_mul _
    have hintR : IntegrableOn (fun r => ∑ k ∈ range m, (m : ℝ) * (‖Ek k r‖ ^ 2 * sn13W X r)) sn13I :=
      integrable_finsetSum _ fun k _ => hint_k k
    have hpt (r : ℝ) : ‖Zone r‖ ^ 2 * sn13W X r ≤
        ∑ k ∈ range m, (m : ℝ) * (‖Ek k r‖ ^ 2 * sn13W X r) := by
      have hcs : ‖Zone r‖ ^ 2 ≤ (m : ℝ) * ∑ k ∈ range m, ‖Ek k r‖ ^ 2 := by
        have h := sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1 : ℝ)) (fun k => ‖Ek k r‖)
        simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, one_mul] at h
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h
      refine (mul_le_mul_of_nonneg_right hcs (sn13W0 hXp r).1).trans_eq ?_
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun k _ => by ring
    refine (integral_mono hintL hintR hpt).trans ?_
    rw [integral_finsetSum _ fun k _ => hint_k k]
    have hterm_k (k : ℕ) : (∫ r in sn13I, (m : ℝ) * (‖Ek k r‖ ^ 2 * sn13W X r)) ≤
        (m : ℝ) * (3000000000 * Mα ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 3) := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hm_nn
      exact sn13ShellWeightedL2 Z rh Γ hN hX ha hla hab hBN hη0 hη1 hηX ha₀ hab₀ hb₀ hg c hc σ hσ α hMα
    refine (sum_le_sum fun k _ => hterm_k k).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, ← sq]
    have hm_sq : (m : ℝ) ^ 2 ≤ 9 * Real.log (N : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ hm_nn hm_le 2
      linarith [this]
    have hlog4 : (1 : ℝ) ≤ Real.log (N : ℝ) ^ 4 := by
      have h1 : 1 ≤ Real.log (N : ℝ) := by linarith
      exact one_le_pow₀ h1
    calc
      (m : ℝ) ^ 2 * (3000000000 * Mα ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 3)
          ≤ (9 * Real.log (N : ℝ) ^ 2) * (3000000000 * Mα ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right hm_sq (by positivity)
      _ = 27000000000 * Mα ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 5 := by ring
      _ ≤ (10 ^ 12 / 2 : ℝ) * Mα ^ 2 * (N : ℝ) * (Real.log (N : ℝ) ^ 5 * Real.log (N : ℝ) ^ 4) := by
            have h1 : 27000000000 * Mα ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 5 ≤
                27000000000 * Mα ^ 2 * (N : ℝ) * (Real.log (N : ℝ) ^ 5 * Real.log (N : ℝ) ^ 4) := by
              nlinarith [show 0 ≤ Mα ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 5 by positivity]
            have h2 : (27000000000 : ℝ) ≤ 10 ^ 12 / 2 := by norm_num
            nlinarith [show 0 ≤ Mα ^ 2 * (N : ℝ) * (Real.log (N : ℝ) ^ 5 * Real.log (N : ℝ) ^ 4) by positivity]
      _ = (10 ^ 12 / 2 : ℝ) * Mα ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 9 := by ring
  have hint_tot : IntegrableOn (fun r => ‖Zlam r + Zone r‖ ^ 2 * sn13W X r) sn13I := by
    have h1 : Continuous Zlam := by
      unfold Zlam
      exact continuous_finsetSum _ fun _ _ => continuous_const.mul (sn13Erc _)
    have h2 : Continuous Zone :=
      continuous_finsetSum _ (fun _ _ => continuous_finsetSum _ (fun _ _ => continuous_const.mul (sn13Erc _)))
    exact sn13Wint hXp (fun r => Zlam r + Zone r) (h1.add h2)
  have hint_lam : IntegrableOn (fun r => 2 * (‖Zlam r‖ ^ 2 * sn13W X r)) sn13I := by
    have h1 : Continuous Zlam := by
      unfold Zlam
      exact continuous_finsetSum _ fun _ _ => continuous_const.mul (sn13Erc _)
    exact (sn13Wint hXp Zlam h1).const_mul 2
  have hint_one : IntegrableOn (fun r => 2 * (‖Zone r‖ ^ 2 * sn13W X r)) sn13I := by
    have h2 : Continuous Zone :=
      continuous_finsetSum _ (fun _ _ => continuous_finsetSum _ (fun _ _ => continuous_const.mul (sn13Erc _)))
    exact (sn13Wint hXp Zone h2).const_mul 2
  simp only [hpart]
  refine (integral_mono hint_tot (hint_lam.add hint_one) fun r => ?_).trans ?_
  · have hsq : ‖Zlam r + Zone r‖ ^ 2 ≤ 2 * ‖Zlam r‖ ^ 2 + 2 * ‖Zone r‖ ^ 2 := by
      have htri := (norm_add_le (Zlam r) (Zone r))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖Zlam r‖ - ‖Zone r‖)]
    refine (mul_le_mul_of_nonneg_right hsq (sn13W0 hXp r).1).trans_eq ?_
    simp only [Pi.add_apply]
    ring
  simp only [Pi.add_apply]
  rw [integral_add hint_lam hint_one, integral_const_mul, integral_const_mul]
  linarith

lemma sn13D_le_of_energy {X E₁ E₂ : ℝ} {N : ℕ} (hN : 200 ≤ N) (hX : X = (N : ℝ) / 2)
    (I : Finset ℕ) (f₁ f₂ : ℕ → ℂ) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hf₁ : (∫ r in sn13I, ‖sn13Z I (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * f₁ n) r‖ ^ 2 * sn13W X r) ≤ E₁ ^ 2)
    (hf₂ : (∫ r in sn13I, ‖sn13Z I (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * f₂ n) r‖ ^ 2 * sn13W X r) ≤ E₂ ^ 2) :
    ‖sn13D I N f₁ f₂‖ ≤ 3 * E₁ * E₂ := by
  have hXp : 4 ≤ X := by linarith [show (200 : ℝ) ≤ N by exact_mod_cast hN]
  let g₁ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * f₁ n
  let g₂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * f₂ n
  have hD_eq : sn13D I N f₁ f₂ =
      ∫ r in sn13I, sn13Z I g₁ r * sn13Z I g₂ r * star (sn13K (N + 1) r) := by
    rw [sn13Triple I g₁ g₂ N]
    unfold sn13D g₁ g₂
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    split_ifs <;> simp [Complex.ofReal_mul] <;> ring
  rw [hD_eq]
  have hfloor : ⌊2 * X⌋₊ + 1 = N + 1 := by
    have : 2 * X = (N : ℝ) := by rw [hX]; ring
    rw [this, Nat.floor_natCast]
  let T : ℝ → ℂ := fun r => sn13Z I g₁ r * sn13Z I g₂ r * star (sn13K (N + 1) r)
  have hiT : IntegrableOn T sn13I :=
    (((sn13Zc I g₁).mul (sn13Zc I g₂)).mul (sn13Kc (N + 1)).star).continuousOn.integrableOn_Icc
  have hi1 : IntegrableOn (fun r => (3 / 2 : ℝ) * (E₂ / E₁) * (‖sn13Z I g₁ r‖ ^ 2 * sn13W X r)) sn13I :=
    (sn13Wint hXp (sn13Z I g₁) (sn13Zc I g₁)).const_mul _
  have hi2 : IntegrableOn (fun r => (3 / 2 : ℝ) * (E₁ / E₂) * (‖sn13Z I g₂ r‖ ^ 2 * sn13W X r)) sn13I :=
    (sn13Wint hXp (sn13Z I g₂) (sn13Zc I g₂)).const_mul _
  refine (norm_integral_le_integral_norm T).trans ?_
  refine (integral_mono_ae hiT.norm (hi1.add hi2) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (s := sn13I) measurableSet_Icc] with r hr
    have hK : ‖star (sn13K (N + 1) r)‖ ≤ 3 * sn13W X r := by
      rw [norm_star, ← hfloor]
      exact sn13KUpper hr hXp
    have ham : ‖sn13Z I g₁ r‖ * ‖sn13Z I g₂ r‖ ≤
        (1 / 2 : ℝ) * (E₂ / E₁) * ‖sn13Z I g₁ r‖ ^ 2 + (1 / 2 : ℝ) * (E₁ / E₂) * ‖sn13Z I g₂ r‖ ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt (E₂ / E₁) * ‖sn13Z I g₁ r‖ - Real.sqrt (E₁ / E₂) * ‖sn13Z I g₂ r‖) ^ 2 :=
        sq_nonneg _
      have h1 : Real.sqrt (E₂ / E₁) ^ 2 = E₂ / E₁ := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (E₁ / E₂) ^ 2 = E₁ / E₂ := Real.sq_sqrt (by positivity)
      have h3 : Real.sqrt (E₂ / E₁) * Real.sqrt (E₁ / E₂) = 1 := by
        rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hE₁.ne', div_self hE₂.ne', Real.sqrt_one]
      have hsq' :
          Real.sqrt (E₂ / E₁) ^ 2 * ‖sn13Z I g₁ r‖ ^ 2 -
            2 * (Real.sqrt (E₂ / E₁) * Real.sqrt (E₁ / E₂)) * (‖sn13Z I g₁ r‖ * ‖sn13Z I g₂ r‖) +
            Real.sqrt (E₁ / E₂) ^ 2 * ‖sn13Z I g₂ r‖ ^ 2 ≥ 0 := by
        nlinarith [hsq]
      rw [h1, h2, h3] at hsq'
      linarith
    have hprod : ‖T r‖ ≤ (‖sn13Z I g₁ r‖ * ‖sn13Z I g₂ r‖) * (3 * sn13W X r) := by
      unfold T
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left hK (by positivity)
    refine hprod.trans ((mul_le_mul_of_nonneg_right ham (mul_nonneg (by norm_num) (sn13W0 hXp r).1)).trans_eq ?_)
    simp only [Pi.add_apply]
    ring
  simp only [Pi.add_apply]
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hf₁ (by positivity))
    (mul_le_mul_of_nonneg_left hf₂ (by positivity))).trans_eq ?_
  field_simp [hE₁.ne', hE₂.ne']
  ring



