import Mathlib

namespace NonprincipalCharRateAux

open scoped BigOperators
open MeasureTheory intervalIntegral

private lemma two_le_of_ne_one {q' : ℕ} (hq' : 0 < q')
    {χ : DirichletCharacter ℂ q'} (hχ : χ ≠ 1) : 2 ≤ q' := by
  by_contra hlt
  have hq1 : q' = 1 := by omega
  subst hq1
  exact hχ (MulChar.ext' fun x => by rw [Subsingleton.elim x 1, map_one, map_one])

private lemma sum_Ioc_blocks {M : Type*} [AddCommMonoid M]
    (a width k : ℕ) (f : ℕ → M) :
    ∑ n ∈ Finset.Ioc a (a + k * width), f n =
      ∑ j ∈ Finset.range k, ∑ n ∈ Finset.Ioc (a + j * width) (a + (j + 1) * width), f n := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hle₁ : a ≤ a + k * width := Nat.le_add_right _ _
      have hle₂ : a + k * width ≤ a + (k + 1) * width := by
        nlinarith only [Nat.zero_le k, Nat.zero_le width]
      rw [← Finset.sum_Ioc_consecutive f hle₁ hle₂, ih, Finset.sum_range_succ]

private lemma sum_Ioc_period_eq_zero {q' : ℕ} [NeZero q']
    (χ : DirichletCharacter ℂ q') (hχ : χ ≠ 1) (a : ℕ) :
    ∑ n ∈ Finset.Ioc a (a + q'), χ (n : ZMod q') = 0 := by
  let S : Finset ℕ := Finset.Ioc a (a + q')
  have hinj : Set.InjOn (fun n : ℕ => (n : ZMod q')) S := by
    intro n₁ hn₁ n₂ hn₂ hcast
    wlog hle : n₁ ≤ n₂ generalizing n₁ n₂
    · exact (this hn₂ hn₁ hcast.symm (le_of_not_ge hle)).symm
    rcases Finset.mem_Ioc.mp hn₁ with ⟨hn₁lo, hn₁hi⟩
    rcases Finset.mem_Ioc.mp hn₂ with ⟨hn₂lo, hn₂hi⟩
    dsimp only at hcast
    have hdiff_zero : ((n₂ - n₁ : ℕ) : ZMod q') = 0 := by
      rw [Nat.cast_sub hle, hcast, sub_self]
    have hdvd : q' ∣ n₂ - n₁ := (ZMod.natCast_eq_zero_iff (n₂ - n₁) q').mp hdiff_zero
    have hlt : n₂ - n₁ < q' := by omega
    have hzero : n₂ - n₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  have himg_card : (S.image (fun n : ℕ => (n : ZMod q'))).card = Fintype.card (ZMod q') := by
    rw [Finset.card_image_of_injOn hinj, ZMod.card q']
    simp [S, Nat.card_Ioc]
  have himg_univ : S.image (fun n : ℕ => (n : ZMod q')) = Finset.univ :=
    Finset.eq_univ_of_card _ himg_card
  have hsum : (∑ n ∈ S, χ (n : ZMod q')) = ∑ x ∈ Finset.univ, χ x := by
    rw [← himg_univ, Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
  exact hsum.trans (χ.sum_eq_zero_of_ne_one hχ)

private lemma norm_sum_Ioc_dirichlet_le {q' : ℕ} (hq' : 0 < q')
    (χ : DirichletCharacter ℂ q') (hχ : χ ≠ 1) (a b : ℕ) :
    ‖∑ n ∈ Finset.Ioc a b, χ (n : ZMod q')‖ ≤ (q' : ℝ) := by
  have : NeZero q' := ⟨hq'.ne'⟩
  by_cases hab : b ≤ a
  · have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (not_lt.mpr hab)
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  · have hlt : a < b := lt_of_not_ge hab
    let k : ℕ := (b - a) / q'
    have hk_le : a + k * q' ≤ b := by
      have h1 : k * q' ≤ b - a := Nat.div_mul_le_self (b - a) q'
      omega
    have hsplit := Finset.sum_Ioc_consecutive (fun n : ℕ => χ (n : ZMod q'))
      (Nat.le_add_right a (k * q')) hk_le
    rw [← hsplit, sum_Ioc_blocks a q' k]
    have hzero_blocks :
        (∑ j ∈ Finset.range k,
          ∑ n ∈ Finset.Ioc (a + j * q') (a + (j + 1) * q'), χ (n : ZMod q')) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have heq : a + (j + 1) * q' = (a + j * q') + q' := by ring
      rw [heq]
      exact sum_Ioc_period_eq_zero χ hχ (a + j * q')
    rw [hzero_blocks, zero_add]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ n ∈ Finset.Ioc (a + k * q') b, ‖χ (n : ZMod q')‖
          ≤ ∑ _n ∈ Finset.Ioc (a + k * q') b, (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => χ.norm_le_one _
      _ = ((Finset.Ioc (a + k * q') b).card : ℝ) := by simp
      _ ≤ (q' : ℝ) := by
            have hrem : b - (a + k * q') = (b - a) % q' := by
              have hdm : k * q' + (b - a) % q' = b - a := by
                dsimp [k]
                rw [mul_comm]
                exact Nat.div_add_mod (b - a) q'
              omega
            have hcard : (Finset.Ioc (a + k * q') b).card ≤ q' := by
              rw [Nat.card_Ioc, hrem]
              exact (Nat.mod_lt (b - a) hq').le
            exact_mod_cast hcard

private lemma norm_shortOpen_le_shortClosed_add_one
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) {s H : ℝ} (_hs : 0 ≤ s) :
    ‖∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + H⌋₊, f n‖ ≤
      ‖∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n‖ + 1 := by
  have hfl_le : ⌊s⌋₊ ≤ ⌈s⌉₊ := Nat.floor_le_ceil s
  have hce_le : ⌈s⌉₊ ≤ ⌊s⌋₊ + 1 :=
    Nat.ceil_le.mpr (by exact_mod_cast (Nat.lt_floor_add_one s).le)
  have hcases : ⌈s⌉₊ = ⌊s⌋₊ ∨ ⌈s⌉₊ = ⌊s⌋₊ + 1 := by omega
  rcases hcases with hce | hce
  · by_cases htop : ⌊s + H⌋₊ < ⌊s⌋₊
    · have h1 : Finset.Ioc ⌊s⌋₊ ⌊s + H⌋₊ = ∅ := Finset.Ioc_eq_empty (not_lt.mpr htop.le)
      rw [h1, Finset.sum_empty, norm_zero]
      linarith [norm_nonneg (∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n)]
    · have hle : ⌊s⌋₊ ≤ ⌊s + H⌋₊ := le_of_not_gt htop
      have hcc : Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊ = insert ⌊s⌋₊ (Finset.Ioc ⌊s⌋₊ ⌊s + H⌋₊) := by
        rw [hce]
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
        omega
      have hnot : ⌊s⌋₊ ∉ Finset.Ioc ⌊s⌋₊ ⌊s + H⌋₊ := by simp
      have hsum :
          (∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + H⌋₊, f n) =
            (∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n) - f ⌊s⌋₊ := by
        rw [hcc, Finset.sum_insert hnot]
        ring
      rw [hsum]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (hf ⌊s⌋₊))
  · have heq : Finset.Ioc ⌊s⌋₊ ⌊s + H⌋₊ = Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊ := by
      rw [hce]
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    rw [heq]
    linarith

private lemma mean_le_sqrt_mean_sq
    {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg_nn : ∀ s ∈ Set.Icc T (2 * T), 0 ≤ g s)
    (hg_int : IntervalIntegrable g volume T (2 * T))
    (hg2_int : IntervalIntegrable (fun s => (g s) ^ 2) volume T (2 * T)) :
    (∫ s in T..(2 * T), g s) / T ≤ Real.sqrt ((∫ s in T..(2 * T), (g s) ^ 2) / T) := by
  let μ : ℝ := (∫ s in T..(2 * T), g s) / T
  let V : ℝ := (∫ s in T..(2 * T), (g s) ^ 2) / T
  have hI1 : IntervalIntegrable (fun s => 2 * μ * g s) volume T (2 * T) :=
    hg_int.const_mul (2 * μ)
  have hI2 : IntervalIntegrable (fun _ : ℝ => μ ^ 2) volume T (2 * T) :=
    intervalIntegrable_const
  have hquad_int : IntervalIntegrable (fun s => (g s) ^ 2 - 2 * μ * g s + μ ^ 2) volume T (2 * T) :=
    (hg2_int.sub hI1).add hI2
  have hquad_nn : 0 ≤ ∫ s in T..(2 * T), ((g s) ^ 2 - 2 * μ * g s + μ ^ 2) := by
    refine intervalIntegral.integral_nonneg (by linarith) fun s _ => ?_
    have hsq : (g s - μ) ^ 2 = (g s) ^ 2 - 2 * μ * g s + μ ^ 2 := by ring
    rw [← hsq]
    exact sq_nonneg _
  have hlen : 2 * T - T = T := by ring
  have hquad_eq :
      (∫ s in T..(2 * T), ((g s) ^ 2 - 2 * μ * g s + μ ^ 2)) = T * (V - μ ^ 2) := by
    rw [intervalIntegral.integral_add (hg2_int.sub hI1) hI2,
      intervalIntegral.integral_sub hg2_int hI1,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, hlen]
    have h1 : (∫ s in T..(2 * T), g s) = T * μ := by
      dsimp [μ]
      field_simp [hT.ne']
    have h2 : (∫ s in T..(2 * T), (g s) ^ 2) = T * V := by
      dsimp [V]
      field_simp [hT.ne']
    rw [h1, h2]
    ring
  rw [hquad_eq] at hquad_nn
  have hmu_le_V : μ ^ 2 ≤ V := by nlinarith
  have hmu_nn : 0 ≤ μ := by
    refine div_nonneg ?_ hT.le
    exact intervalIntegral.integral_nonneg (by linarith) fun s hs => hg_nn s hs
  calc
    μ = Real.sqrt (μ ^ 2) := (Real.sqrt_sq hmu_nn).symm
    _ ≤ Real.sqrt V := Real.sqrt_le_sqrt hmu_le_V

private lemma intervalIntegrable_shortOpen_norm
    (g : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ n, ‖g n‖ ≤ B)
    {a b h : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + h⌋₊, g n‖) volume a b := by
  let N : ℕ := ⌊b + h⌋₊
  let S : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.Icc 0 N, if (⌊t⌋₊ < n ∧ n ≤ ⌊t + h⌋₊) then g n else 0
  have hmeas_S : Measurable (fun t : ℝ => ‖S t‖) := by
    refine (Finset.measurable_sum (Finset.Icc 0 N) fun n _ => ?_).norm
    have h1 : MeasurableSet {t : ℝ | ⌊t⌋₊ < n} :=
      Nat.measurable_floor (MeasurableSet.of_discrete (s := Set.Iio n))
    have h2 : MeasurableSet {t : ℝ | n ≤ ⌊t + h⌋₊} :=
      (Nat.measurable_floor.comp (measurable_id.add_const h))
        (MeasurableSet.of_discrete (s := Set.Ici n))
    exact measurable_const.ite (h1.inter h2) measurable_const
  have hint_S : IntervalIntegrable (fun t : ℝ => ‖S t‖) volume a b := by
    refine (intervalIntegrable_const (c := ((N + 1 : ℕ) : ℝ) * B)).mono_fun'
      hmeas_S.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun t _ => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ n ∈ Finset.Icc 0 N, ‖if (⌊t⌋₊ < n ∧ n ≤ ⌊t + h⌋₊) then g n else 0‖
          ≤ ∑ _n ∈ Finset.Icc 0 N, B := by
            refine Finset.sum_le_sum fun n _ => ?_
            split_ifs
            · exact hg n
            · simpa using hB
      _ = ((N + 1 : ℕ) : ℝ) * B := by simp [Nat.card_Icc]
  refine hint_S.congr_ae ?_
  refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun t ht => ?_)
  rw [Set.uIoc_of_le hab] at ht
  have hhi : ⌊t + h⌋₊ ≤ N := Nat.floor_mono (by linarith [ht.2])
  dsimp only [S]
  refine congrArg norm ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.zero_le, true_and]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨h.2.trans hhi, h.1, h.2⟩⟩

private lemma intervalIntegrable_shortClosed_norm_div
    (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1)
    {a b h : ℝ} (hab : a ≤ b) (hh : 0 < h) :
    IntervalIntegrable
      (fun t : ℝ => ‖∑ n ∈ Finset.Icc ⌈t⌉₊ ⌊t + h⌋₊, g n‖ / h) volume a b ∧
    IntervalIntegrable
      (fun t : ℝ => (‖∑ n ∈ Finset.Icc ⌈t⌉₊ ⌊t + h⌋₊, g n‖ / h) ^ 2) volume a b := by
  let N : ℕ := ⌊b + h⌋₊
  let S : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.Icc 0 N, if (⌈t⌉₊ ≤ n ∧ n ≤ ⌊t + h⌋₊) then g n else 0
  have hmeas_norm : Measurable (fun t : ℝ => ‖S t‖ / h) := by
    refine Measurable.div_const ?_ h
    refine (Finset.measurable_sum (Finset.Icc 0 N) fun n _ => ?_).norm
    have h1 : MeasurableSet {t : ℝ | ⌈t⌉₊ ≤ n} :=
      Nat.measurable_ceil (MeasurableSet.of_discrete (s := Set.Iic n))
    have h2 : MeasurableSet {t : ℝ | n ≤ ⌊t + h⌋₊} :=
      (Nat.measurable_floor.comp (measurable_id.add_const h))
        (MeasurableSet.of_discrete (s := Set.Ici n))
    exact measurable_const.ite (h1.inter h2) measurable_const
  let top1 : ℝ := ((N + 1 : ℕ) : ℝ) / h
  have hbound (t : ℝ) : ‖S t‖ / h ≤ top1 := by
    refine div_le_div_of_nonneg_right ?_ hh.le
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ n ∈ Finset.Icc 0 N, ‖if (⌈t⌉₊ ≤ n ∧ n ≤ ⌊t + h⌋₊) then g n else 0‖
          ≤ ∑ _n ∈ Finset.Icc 0 N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            split_ifs
            · exact hg n
            · simp
      _ = ((N + 1 : ℕ) : ℝ) := by simp [Nat.card_Icc]
  have hint_S1 : IntervalIntegrable (fun t : ℝ => ‖S t‖ / h) volume a b := by
    refine (intervalIntegrable_const (c := top1)).mono_fun'
      hmeas_norm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun t _ => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hh.le)]
    exact hbound t
  have hint_S2 : IntervalIntegrable (fun t : ℝ => (‖S t‖ / h) ^ 2) volume a b := by
    refine (intervalIntegrable_const (c := top1 ^ 2)).mono_fun'
      (hmeas_norm.pow_const 2).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun t _ => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hnn : 0 ≤ ‖S t‖ / h := div_nonneg (norm_nonneg _) hh.le
    have htop1 : 0 ≤ top1 := div_nonneg (Nat.cast_nonneg _) hh.le
    exact sq_le_sq' (by linarith only [hnn, htop1]) (hbound t)
  have hae : ∀ᵐ t ∂volume.restrict (Set.uIoc a b),
      ‖S t‖ = ‖∑ n ∈ Finset.Icc ⌈t⌉₊ ⌊t + h⌋₊, g n‖ := by
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun t ht => ?_)
    rw [Set.uIoc_of_le hab] at ht
    have hhi : ⌊t + h⌋₊ ≤ N := Nat.floor_mono (by linarith [ht.2])
    dsimp only [S]
    refine congrArg norm ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
    exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨h.2.trans hhi, h.1, h.2⟩⟩
  refine ⟨hint_S1.congr_ae ?_, hint_S2.congr_ae ?_⟩
  · filter_upwards [hae] with t ht
    simp only [ht]
  · filter_upwards [hae] with t ht
    simp only [ht]

private lemma largestPrime_mul_eq_max {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    max 1 ((m * n).primeFactors.sup id) =
      max (max 1 (m.primeFactors.sup id)) (max 1 (n.primeFactors.sup id)) := by
  have hpf : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
    Nat.primeFactors_mul hm.ne' hn.ne'
  rw [hpf, Finset.sup_union]
  omega

private lemma smoothIndicator_mul (y : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (if ((max 1 ((m * n).primeFactors.sup id) : ℕ) : ℝ) ≤ y then (1 : ℝ) else 0) =
      (if ((max 1 (m.primeFactors.sup id) : ℕ) : ℝ) ≤ y then (1 : ℝ) else 0) *
        (if ((max 1 (n.primeFactors.sup id) : ℕ) : ℝ) ≤ y then (1 : ℝ) else 0) := by
  have hmax : ((max 1 ((m * n).primeFactors.sup id) : ℕ) : ℝ) =
      max ((max 1 (m.primeFactors.sup id) : ℕ) : ℝ)
        ((max 1 (n.primeFactors.sup id) : ℕ) : ℝ) := by
    rw [largestPrime_mul_eq_max hm hn, Nat.cast_max]
  rw [hmax]
  simp only [max_le_iff]
  by_cases h1 : ((max 1 (m.primeFactors.sup id) : ℕ) : ℝ) ≤ y
  · by_cases h2 : ((max 1 (n.primeFactors.sup id) : ℕ) : ℝ) ≤ y
    · simp only [h1, h2, and_self, ↓reduceIte, mul_one]
    · simp only [h1, h2, and_false, ↓reduceIte, mul_zero]
  · simp only [h1, false_and, ↓reduceIte, zero_mul]

private lemma largestPrime_prime {p : ℕ} (hp : p.Prime) :
    max 1 (p.primeFactors.sup id) = p := by
  rw [hp.primeFactors, Finset.sup_singleton]
  exact max_eq_right hp.one_lt.le

private lemma norm_primeTwist {p : ℕ} (hp : 0 < p) (t : ℝ) :
    ‖((p : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [← Complex.ofReal_natCast p, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
  have hre : (-(t : ℂ) * Complex.I).re = 0 := by simp [Complex.mul_re]
  rw [hre, Real.rpow_zero]

private lemma log_le_of_nonneg_le {x B : ℝ} (hx : 0 ≤ x) (hB : 1 ≤ B) (hxB : x ≤ B) :
    Real.log x ≤ Real.log B := by
  by_cases hx0 : x = 0
  · rw [hx0, Real.log_zero]
    exact Real.log_nonneg hB
  · exact Real.log_le_log (lt_of_le_of_ne hx (Ne.symm hx0)) hxB

private lemma rpow_inv_le_base_inv {x : ℝ} {A : ℕ} (hx : 1 ≤ x) (hA : 10000 ≤ A) :
    x ^ (1 / (A : ℝ)) ≤ x ^ (1 / 10000 : ℝ) := by
  refine Real.rpow_le_rpow_of_exponent_le hx ?_
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hA)

private lemma log_le_sqrt_mul_two {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hsplit : Real.log x = 2 * Real.log (Real.sqrt x) := by
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    calc
      Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; ring
  rw [hsplit]
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  linarith

private lemma log_le_rpow_tenth_mul_ten {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 10 * x ^ (1 / 10 : ℝ) := by
  have hsplit : Real.log x = 10 * Real.log (x ^ (1 / 10 : ℝ)) := by
    rw [Real.log_rpow hx]
    ring
  rw [hsplit]
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < x ^ (1 / 10 : ℝ))
  linarith

private lemma log_le_rpow_third_mul_three {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 3 * x ^ (1 / 3 : ℝ) := by
  have hsplit : Real.log x = 3 * Real.log (x ^ (1 / 3 : ℝ)) := by
    rw [Real.log_rpow hx]
    ring
  rw [hsplit]
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < x ^ (1 / 3 : ℝ))
  linarith

private lemma appendix_nonprincipal_bounds (A : ℕ) (hA : 10000 ≤ A) (C₀ : ℝ) (_hC₀ : 1 ≤ C₀) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (u Z : ℝ) (D : ℕ),
      u ∈ Set.Icc (1 : ℝ) (Real.log (Real.log X)) → 0 < Z → 0 < D →
      |Real.log (Z / X)| ≤ 104 * (Real.log X) ^ (1 / (A : ℝ)) →
      (1 / 2 : ℝ) * ((Real.log X) ^ (1 / (A : ℝ))) ^ (199 / 200 : ℝ) ≤ Real.log D →
      Real.log D ≤ 2 * (Real.log X) ^ (1 / (A : ℝ)) →
      ∀ q d : ℕ, 0 < q → (q : ℝ) ≤ Real.sqrt (Real.log D) → 0 < d → d ∣ q →
      let M : ℕ := ⌊(D : ℝ) * (Real.log D) ^ (-20 : ℝ)⌋₊
      let T : ℝ := Z / (d : ℝ)
      let H : ℝ := (M : ℝ) / (d : ℝ)
      let y : ℝ := X ^ (1 / u)
      let y' : ℝ := min y T
      let q' : ℕ := q / d
      1 ≤ Real.log X ∧
      Real.exp 1 ≤ T ∧
      2 ≤ y' ∧
      y' ≤ T ∧
      1 ≤ y ∧
      10 ≤ H ∧
      H ≤ T ∧
      1 ≤ Real.log D ∧
      1 ≤ Real.log T ∧
      (q' : ℝ) / H ≤ (Real.log D) ^ (-4 / 5 : ℝ) ∧
      1 / H ≤ (Real.log D) ^ (-4 / 5 : ℝ) ∧
      1 + Real.log (q' : ℝ) + (Real.log (3 + T)) ^ (2 / 3 : ℝ) ≤ 3 * (Real.log (3 + T)) ^ (2 / 3 : ℝ) ∧
      (1 / 6 : ℝ) * Real.log (Real.log X) ≤
        Real.log (Real.log y') - (2 / 3 : ℝ) * Real.log (Real.log (3 + T)) - C₀ ∧
      (Real.log X) ^ (-1 / 6 : ℝ) ≤ (Real.log D) ^ (-8 / 5 : ℝ) ∧
      (Real.log (Real.log H) / Real.log H) ^ 2 ≤ (Real.log D) ^ (-8 / 5 : ℝ) ∧
      (Real.log T) ^ (-1 / 50 : ℝ) ≤ (Real.log D) ^ (-8 / 5 : ℝ) := by
  let M₀ : ℝ := max (40 * (Nat.factorial 24 : ℝ)) (2 * (400 : ℝ) ^ 5)
  let L₀ : ℝ := max (Real.exp (max 1000 (12 * (C₀ + 2)))) (max (M₀ ^ (2 * A)) ((8 : ℝ) ^ 100))
  refine ⟨Real.exp L₀, ?_⟩
  intro X hX u Z D hu hZ hD hZX hDlo hDhi q d hq hq_sqrt hd hdq
  dsimp only
  have hL : L₀ ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos L₀) hX
    simpa only [Real.log_exp] using h
  have hL_exp : Real.exp (max 1000 (12 * (C₀ + 2))) ≤ Real.log X := (le_max_left _ _).trans hL
  have hL_big : M₀ ^ (2 * A) ≤ Real.log X := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL_8 : (8 : ℝ) ^ 100 ≤ Real.log X := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hL_ge_1000 : (1000 : ℝ) ≤ Real.log X := by
    have h8 : (1000 : ℝ) ≤ (8 : ℝ) ^ 100 := by norm_num
    exact h8.trans hL_8
  have hLpos : 0 < Real.log X := by linarith
  have hL1 : 1 ≤ Real.log X := by linarith
  have hLL_lo1000 : (1000 : ℝ) ≤ Real.log (Real.log X) := by
    have h := Real.log_le_log (Real.exp_pos _) hL_exp
    rw [Real.log_exp] at h
    exact (le_max_left _ _).trans h
  have hLL_C₀ : 12 * (C₀ + 2) ≤ Real.log (Real.log X) := by
    have h := Real.log_le_log (Real.exp_pos _) hL_exp
    rw [Real.log_exp] at h
    exact (le_max_right _ _).trans h
  have hLL_pos : 0 < Real.log (Real.log X) := by linarith
  let G : ℝ := (Real.log X) ^ (1 / (A : ℝ))
  have hG1 : 1 ≤ G := Real.one_le_rpow hL1 (by positivity)
  have hG_inv10k : G ≤ (Real.log X) ^ (1 / 10000 : ℝ) := rpow_inv_le_base_inv hL1 hA
  have hG_sqrt : G ≤ Real.sqrt (Real.log X) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num) |>.trans' hG_inv10k
  have hL_sqrt : (1000 : ℝ) ≤ Real.sqrt (Real.log X) := by
    have h1m : (1000000 : ℝ) ≤ Real.log X := by
      have : (1000000 : ℝ) ≤ (8 : ℝ) ^ 100 := by norm_num
      exact this.trans hL_8
    calc
      (1000 : ℝ) = Real.sqrt ((1000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (Real.log X) := Real.sqrt_le_sqrt (by linarith only [h1m])
  have hG_small : G ≤ (1 / 1000 : ℝ) * Real.log X := by
    have hsq : Real.sqrt (Real.log X) ^ 2 = Real.log X := Real.sq_sqrt hLpos.le
    calc
      G ≤ Real.sqrt (Real.log X) := hG_sqrt
      _ = (1 / 1000 : ℝ) * (1000 * Real.sqrt (Real.log X)) := by ring
      _ ≤ (1 / 1000 : ℝ) * (Real.sqrt (Real.log X) * Real.sqrt (Real.log X)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul_of_nonneg_right hL_sqrt (Real.sqrt_nonneg _)
      _ = (1 / 1000 : ℝ) * Real.log X := by rw [← sq, hsq]
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
  have hG_half : M₀ ≤ G ^ (1 / 2 : ℝ) := by
    have hexp : G ^ (1 / 2 : ℝ) = (Real.log X) ^ (1 / ((2 * A : ℕ) : ℝ)) := by
      dsimp [G]
      rw [← Real.rpow_mul hLpos.le]
      congr 1
      push_cast
      ring
    rw [hexp]
    calc
      M₀ = (M₀ ^ (2 * A)) ^ (1 / ((2 * A : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM₀_pos.le]
            have hne : ((2 * A : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * A ≠ 0)
            rw [mul_one_div_cancel hne, Real.rpow_one]
      _ ≤ (Real.log X) ^ (1 / ((2 * A : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hL_big (by positivity)
  have hlogD_M₀ : (1 / 2 : ℝ) * M₀ ≤ Real.log D := by
    have h1 : G ^ (1 / 2 : ℝ) ≤ G ^ (199 / 200 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hG1 (by norm_num)
    calc
      (1 / 2 : ℝ) * M₀ ≤ (1 / 2 : ℝ) * G ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hG_half (by norm_num)
      _ ≤ (1 / 2 : ℝ) * G ^ (199 / 200 : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ Real.log D := hDlo
  have hlogD_24 : 20 * (Nat.factorial 24 : ℝ) ≤ Real.log D := by
    have hle : 40 * (Nat.factorial 24 : ℝ) ≤ M₀ := le_max_left _ _
    linarith
  have hlogD_400 : (400 : ℝ) ^ 5 ≤ Real.log D := by
    have hle : 2 * (400 : ℝ) ^ 5 ≤ M₀ := le_max_right _ _
    linarith
  have h24_ge : (1000 : ℝ) ≤ (Nat.factorial 24 : ℝ) := by
    have h5 : 1000 ≤ Nat.factorial 24 := by
      have h7 : Nat.factorial 7 = 5040 := by decide
      have hle : Nat.factorial 7 ≤ Nat.factorial 24 := Nat.factorial_le (by omega)
      omega
    exact_mod_cast h5
  have hlogD_ge10k : (10000 : ℝ) ≤ Real.log D := by linarith
  have hlogD_pos : 0 < Real.log D := by linarith
  have hlogD1 : 1 ≤ Real.log D := by linarith
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hD_pow24 : (Real.log D) ^ 24 / (Nat.factorial 24 : ℝ) ≤ (D : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (Real.log D) hlogD_pos.le 24
    rwa [Real.exp_log hD_pos_r] at h
  have hD_M_lower : 20 * (Real.log D) ^ 3 ≤ (D : ℝ) * (Real.log D) ^ (-20 : ℝ) := by
    have hpow20 : 0 < (Real.log D) ^ (20 : ℕ) := pow_pos hlogD_pos 20
    have hdiv : (Real.log D) ^ 24 / (Nat.factorial 24 : ℝ) / (Real.log D) ^ (20 : ℕ) =
        (Real.log D / (Nat.factorial 24 : ℝ)) * (Real.log D) ^ 3 := by
      rw [show (24 : ℕ) = 20 + 1 + 3 by norm_num, pow_add, pow_add, pow_one]
      field_simp [hlogD_pos.ne']
    have hneg20 : (Real.log D) ^ (-20 : ℝ) = ((Real.log D) ^ (20 : ℕ))⁻¹ := by
      rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogD_pos.le,
        Real.rpow_natCast]
    rw [hneg20, ← div_eq_mul_inv]
    calc
      20 * (Real.log D) ^ 3
          ≤ (Real.log D / (Nat.factorial 24 : ℝ)) * (Real.log D) ^ 3 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [le_div_iff₀ (by positivity)]
            exact hlogD_24
      _ = (Real.log D) ^ 24 / (Nat.factorial 24 : ℝ) / (Real.log D) ^ (20 : ℕ) := hdiv.symm
      _ ≤ (D : ℝ) / (Real.log D) ^ (20 : ℕ) := div_le_div_of_nonneg_right hD_pow24 hpow20.le
  have hD_M_ge4 : 4 ≤ (D : ℝ) * (Real.log D) ^ (-20 : ℝ) := by
    have hcube : (1 : ℝ) ≤ (Real.log D) ^ 3 := one_le_pow₀ hlogD1
    have h1 : (4 : ℝ) ≤ 20 * (Real.log D) ^ 3 := by linarith only [hcube]
    exact h1.trans hD_M_lower
  let M : ℕ := ⌊(D : ℝ) * (Real.log D) ^ (-20 : ℝ)⌋₊
  have hM_lo : (1 / 2 : ℝ) * ((D : ℝ) * (Real.log D) ^ (-20 : ℝ)) ≤ (M : ℝ) := by
    have hlt : (D : ℝ) * (Real.log D) ^ (-20 : ℝ) - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    linarith only [hlt, hD_M_ge4]
  have hM_le_D : (M : ℝ) ≤ (D : ℝ) := by
    have hm1 : (M : ℝ) ≤ (D : ℝ) * (Real.log D) ^ (-20 : ℝ) := Nat.floor_le (by positivity)
    have hrp : (Real.log D) ^ (-20 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlogD1 (by norm_num)
    exact hm1.trans (mul_le_of_le_one_right hD_pos_r.le hrp)
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdq_r : (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd hq hdq
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hd_le_sqrt : (d : ℝ) ≤ Real.sqrt (Real.log D) := hdq_r.trans hq_sqrt
  have hsqrt_le_logD : Real.sqrt (Real.log D) ≤ Real.log D := by
    rw [Real.sqrt_le_left hlogD_pos.le]
    exact le_self_pow₀ hlogD1 (by norm_num)
  have hd_le_logD : (d : ℝ) ≤ Real.log D := hd_le_sqrt.trans hsqrt_le_logD
  let T : ℝ := Z / (d : ℝ)
  let H : ℝ := (M : ℝ) / (d : ℝ)
  have hH_lower : 10 * (Real.log D) ^ 2 ≤ H := by
    dsimp [H]
    calc
      10 * (Real.log D) ^ 2 = (1 / 2 : ℝ) * (20 * (Real.log D) ^ 3) / Real.log D := by
            field_simp [hlogD_pos.ne']
            ring
      _ ≤ (1 / 2 : ℝ) * ((D : ℝ) * (Real.log D) ^ (-20 : ℝ)) / (d : ℝ) := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hD_M_lower (by norm_num)) hd_pos_r hd_le_logD
      _ ≤ (M : ℝ) / (d : ℝ) := div_le_div_of_nonneg_right hM_lo hd_pos_r.le
  have hH_ge_sq : (Real.log D) ^ 2 ≤ H := by
    nlinarith only [hH_lower, sq_nonneg (Real.log D)]
  have hH_ge10 : 10 ≤ H := by
    have h1 : (10 : ℝ) ≤ 10 * (Real.log D) ^ 2 := by nlinarith only [hlogD1]
    exact h1.trans hH_lower
  have hH_pos : 0 < H := by linarith only [hH_ge10]
  have hZ_lo : Real.log X - 104 * G ≤ Real.log Z := by
    have h1 := (abs_le.mp hZX).1
    rw [Real.log_div hZ.ne' hXpos.ne'] at h1
    linarith only [h1]
  have hZ_hi : Real.log Z ≤ Real.log X + 104 * G := by
    have h1 := (abs_le.mp hZX).2
    rw [Real.log_div hZ.ne' hXpos.ne'] at h1
    linarith only [h1]
  have hlogD_le_L : Real.log D ≤ (2 / 1000 : ℝ) * Real.log X := by
    have hDhi' : Real.log D ≤ 2 * G := hDhi
    linarith only [hDhi', hG_small]
  have hlogd_le : Real.log (d : ℝ) ≤ (2 / 1000 : ℝ) * Real.log X := by
    have hd_log_le : Real.log (d : ℝ) ≤ (d : ℝ) :=
      (Real.log_le_sub_one_of_pos hd_pos_r).trans (by linarith only [hd_ge1])
    exact hd_log_le.trans (hd_le_logD.trans hlogD_le_L)
  have hT_pos : 0 < T := div_pos hZ hd_pos_r
  have hlogT_lo : (1 / 2 : ℝ) * Real.log X ≤ Real.log T := by
    dsimp [T]
    rw [Real.log_div hZ.ne' hd_pos_r.ne']
    linarith only [hZ_lo, hG_small, hlogd_le, hLpos]
  have hlogT_hi : Real.log T ≤ 2 * Real.log X := by
    dsimp [T]
    rw [Real.log_div hZ.ne' hd_pos_r.ne']
    have hd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd_ge1
    linarith only [hZ_hi, hG_small, hd_nn, hLpos]
  have hlogT1 : 1 ≤ Real.log T := by linarith only [hlogT_lo, hL_ge_1000]
  have hlogT_pos : 0 < Real.log T := by linarith only [hlogT1]
  have hT_exp : Real.exp 1 ≤ T := by
    have hexp := Real.exp_le_exp.mpr hlogT1
    rwa [Real.exp_log hT_pos] at hexp
  have hD_le_Z : (D : ℝ) ≤ Z := by
    have hle : Real.log D ≤ Real.log Z := by linarith only [hlogD_le_L, hZ_lo, hG_small, hLpos]
    have hexp := Real.exp_le_exp.mpr hle
    rwa [Real.exp_log hD_pos_r, Real.exp_log hZ] at hexp
  have hH_le_T : H ≤ T := div_le_div_of_nonneg_right (hM_le_D.trans hD_le_Z) hd_pos_r.le
  let y : ℝ := X ^ (1 / u)
  let y' : ℝ := min y T
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hXpos _
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
  have hlogy_lo : Real.log X / Real.log (Real.log X) ≤ Real.log y := by
    dsimp [y]
    rw [Real.log_rpow hXpos, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left hLpos.le hu_pos hu.2
  have hlogy_ge_1 : 1 ≤ Real.log y := by
    have hlogL_le_L : Real.log (Real.log X) ≤ Real.log X :=
      (Real.log_le_sub_one_of_pos hLpos).trans (by linarith only [])
    have h1 : 1 ≤ Real.log X / Real.log (Real.log X) := (one_le_div hLL_pos).mpr hlogL_le_L
    exact h1.trans hlogy_lo
  have hy_ge1 : 1 ≤ y := by
    have h := Real.exp_le_exp.mpr (zero_le_one.trans hlogy_ge_1)
    rwa [Real.exp_zero, Real.exp_log hy_pos] at h
  have hlogy'_lo : Real.log X / Real.log (Real.log X) ≤ Real.log y' := by
    dsimp [y']
    rcases min_cases y T with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; exact hlogy_lo
    · rw [hm]
      have h1 : Real.log X / Real.log (Real.log X) ≤ (1 / 2 : ℝ) * Real.log X := by
        have h2 : 2 ≤ Real.log (Real.log X) := by linarith
        calc
          Real.log X / Real.log (Real.log X) ≤ Real.log X / 2 :=
            div_le_div_of_nonneg_left hLpos.le (by norm_num) h2
          _ = (1 / 2 : ℝ) * Real.log X := by ring
      exact h1.trans hlogT_lo
  have hlogy'_ge_1 : 1 ≤ Real.log y' := by
    have hlogL_le_L : Real.log (Real.log X) ≤ Real.log X :=
      (Real.log_le_sub_one_of_pos hLpos).trans (by linarith only [])
    exact ((one_le_div hLL_pos).mpr hlogL_le_L).trans hlogy'_lo
  have hy'_pos : 0 < y' := lt_min hy_pos hT_pos
  have hy'_ge2 : 2 ≤ y' := by
    have hexp := Real.exp_le_exp.mpr hlogy'_ge_1
    rw [Real.exp_log hy'_pos] at hexp
    linarith [Real.exp_one_gt_d9]
  have hy'_le_T : y' ≤ T := min_le_right y T
  let q' : ℕ := q / d
  have hq'_le_q : (q' : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_le_self q d
  have hq'_le_sqrt : (q' : ℝ) ≤ Real.sqrt (Real.log D) := hq'_le_q.trans hq_sqrt
  have hq'_div_H : (q' : ℝ) / H ≤ (Real.log D) ^ (-4 / 5 : ℝ) := by
    have h1 : (q' : ℝ) / H ≤ Real.log D / (Real.log D) ^ 2 :=
      div_le_div₀ hlogD_pos.le (hq'_le_sqrt.trans hsqrt_le_logD) (by positivity) hH_ge_sq
    have h2 : Real.log D / (Real.log D) ^ 2 = (Real.log D)⁻¹ := by
      field_simp [hlogD_pos.ne']
    have h3 : (Real.log D)⁻¹ ≤ (Real.log D) ^ (-4 / 5 : ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hlogD1 (by norm_num)
    exact h1.trans (h2 ▸ h3)
  have h1_div_H : 1 / H ≤ (Real.log D) ^ (-4 / 5 : ℝ) := by
    have hq'_ge1 : (1 : ℝ) ≤ (q' : ℝ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd hq hdq) hd
    exact (div_le_div_of_nonneg_right hq'_ge1 hH_pos.le).trans hq'_div_H
  have hW_ge_27 : 27 ≤ Real.log (3 + T) := by
    have hT_big : 500 ≤ T := by
      have hlogT_ge500 : 500 ≤ Real.log T := by linarith
      have hT_ge : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
      linarith
    have h3T : Real.log T ≤ Real.log (3 + T) := Real.log_le_log hT_pos (by linarith)
    linarith
  have hW_pos : 0 < Real.log (3 + T) := by linarith
  have hW_ge1 : 1 ≤ Real.log (3 + T) := by linarith
  have hq'_log_bound :
      1 + Real.log (q' : ℝ) + (Real.log (3 + T)) ^ (2 / 3 : ℝ) ≤
        3 * (Real.log (3 + T)) ^ (2 / 3 : ℝ) := by
    have h1_le_W23 : (1 : ℝ) ≤ (Real.log (3 + T)) ^ (2 / 3 : ℝ) :=
      Real.one_le_rpow hW_ge1 (by norm_num)
    have hq'_le_logT : (q' : ℝ) ≤ Real.log T :=
      (hq'_le_sqrt.trans hsqrt_le_logD).trans (hlogD_le_L.trans (by linarith))
    have hlog_q' : Real.log (q' : ℝ) ≤ Real.log (Real.log (3 + T)) := by
      have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd hq hdq) hd
      exact (Real.log_le_log hq'_pos hq'_le_logT).trans
        (Real.log_le_log hlogT_pos (Real.log_le_log hT_pos (by linarith)))
    have hlogW_le : Real.log (Real.log (3 + T)) ≤ (Real.log (3 + T)) ^ (2 / 3 : ℝ) := by
      have h1 : (Real.log (3 + T)) ^ (1 / 3 : ℝ) ≥ 3 := by
        calc
          (3 : ℝ) = ((27 : ℝ)) ^ (1 / 3 : ℝ) := by norm_num
          _ ≤ (Real.log (3 + T)) ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) hW_ge_27 (by norm_num)
      have h2 := log_le_rpow_third_mul_three hW_pos
      have hpow : (Real.log (3 + T)) ^ (1 / 3 : ℝ) * (Real.log (3 + T)) ^ (1 / 3 : ℝ) =
          (Real.log (3 + T)) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hW_pos]
        congr 1
        norm_num
      have h3 : 3 * (Real.log (3 + T)) ^ (1 / 3 : ℝ) ≤ (Real.log (3 + T)) ^ (2 / 3 : ℝ) := by
        rw [← hpow]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      exact h2.trans h3
    linarith [h1_le_W23, hlog_q', hlogW_le]
  have h_dist_gap :
      (1 / 6 : ℝ) * Real.log (Real.log X) ≤
        Real.log (Real.log y') - (2 / 3 : ℝ) * Real.log (Real.log (3 + T)) - C₀ := by
    have hT_ge3 : 3 ≤ T := by linarith
    have hlog_3T' : Real.log (3 + T) ≤ 4 * Real.log X := by
      have h1 : 3 + T ≤ 2 * T := by linarith
      have h2 : Real.log (3 + T) ≤ Real.log (2 * T) := Real.log_le_log (by linarith) h1
      rw [Real.log_mul (by norm_num) hT_pos.ne'] at h2
      have hlog2_le : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hlog_W_le : Real.log (Real.log (3 + T)) ≤ Real.log 4 + Real.log (Real.log X) := by
      have h1 := Real.log_le_log hW_pos hlog_3T'
      rwa [Real.log_mul (by norm_num) hLpos.ne'] at h1
    have hlog_y'_lo :
        Real.log (Real.log X) - Real.log (Real.log (Real.log X)) ≤ Real.log (Real.log y') := by
      have hdiv_pos : 0 < Real.log X / Real.log (Real.log X) := div_pos hLpos hLL_pos
      have h1 := Real.log_le_log hdiv_pos hlogy'_lo
      rwa [Real.log_div hLpos.ne' hLL_pos.ne'] at h1
    have hLLL_le : Real.log (Real.log (Real.log X)) ≤ (1 / 12 : ℝ) * Real.log (Real.log X) := by
      have hsq : (24 : ℝ) ≤ Real.sqrt (Real.log (Real.log X)) := by
        calc
          (24 : ℝ) = Real.sqrt ((24 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (Real.log (Real.log X)) := Real.sqrt_le_sqrt (by linarith only [hLL_lo1000])
      have hsq2 : Real.sqrt (Real.log (Real.log X)) ^ 2 = Real.log (Real.log X) :=
        Real.sq_sqrt hLL_pos.le
      have hs_nn : 0 ≤ Real.sqrt (Real.log (Real.log X)) := Real.sqrt_nonneg _
      calc
        Real.log (Real.log (Real.log X)) ≤ 2 * Real.sqrt (Real.log (Real.log X)) :=
          log_le_sqrt_mul_two hLL_pos
        _ ≤ (1 / 12 : ℝ) * (Real.sqrt (Real.log (Real.log X)) * Real.sqrt (Real.log (Real.log X))) := by
          nlinarith only [hsq, hs_nn]
        _ = (1 / 12 : ℝ) * Real.log (Real.log X) := by rw [← sq, hsq2]
    have hlog4_le : Real.log 4 ≤ 2 := by
      have h2 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        ring
      have hlog2_lt : Real.log 2 ≤ 1 := by
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [h2, hlog2_lt]
    have hC₀_bound : C₀ + (2 / 3 : ℝ) * Real.log 4 ≤ (1 / 12 : ℝ) * Real.log (Real.log X) := by
      linarith only [hLL_C₀, hlog4_le]
    linarith only [hlog_W_le, hlog_y'_lo, hLLL_le, hC₀_bound]
  have hlogD85_bound : (Real.log D) ^ (8 / 5 : ℝ) ≤ 4 * (Real.log X) ^ (1 / 1000 : ℝ) := by
    have h1 : Real.log D ≤ 2 * (Real.log X) ^ (1 / 10000 : ℝ) := by
      exact hDhi.trans (mul_le_mul_of_nonneg_left hG_inv10k (by norm_num))
    have h2 : (Real.log D) ^ (8 / 5 : ℝ) ≤ (2 * (Real.log X) ^ (1 / 10000 : ℝ)) ^ (8 / 5 : ℝ) :=
      Real.rpow_le_rpow hlogD_pos.le h1 (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hLpos.le] at h2
    have h2_le_4 : (2 : ℝ) ^ (8 / 5 : ℝ) ≤ 4 := by
      calc
        (2 : ℝ) ^ (8 / 5 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have hL_pow_le : (Real.log X) ^ ((1 / 10000 : ℝ) * (8 / 5)) ≤ (Real.log X) ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    exact h2.trans (mul_le_mul h2_le_4 hL_pow_le (by positivity) (by norm_num))
  have hL_100 : (8 : ℝ) ≤ (Real.log X) ^ (1 / 100 : ℝ) := by
    calc
      (8 : ℝ) = ((8 : ℝ) ^ 100) ^ (1 / 100 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ (Real.log X) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hL_8 (by norm_num)
  have hL_16_bound : (Real.log X) ^ (-1 / 6 : ℝ) ≤ (Real.log D) ^ (-8 / 5 : ℝ) := by
    have hpos : (Real.log D) ^ (8 / 5 : ℝ) ≤ (Real.log X) ^ (1 / 6 : ℝ) := by
      have h1 : (Real.log X) ^ (1 / 100 : ℝ) ≤ (Real.log X) ^ (1 / 6 - 1 / 1000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      have h2 : 4 * (Real.log X) ^ (1 / 1000 : ℝ) ≤
          (Real.log X) ^ (1 / 6 - 1 / 1000 : ℝ) * (Real.log X) ^ (1 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_right ((by linarith : (4 : ℝ) ≤ 8).trans (hL_100.trans h1)) (by positivity)
      have h3 : (Real.log X) ^ (1 / 6 - 1 / 1000 : ℝ) * (Real.log X) ^ (1 / 1000 : ℝ) =
          (Real.log X) ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_add hLpos]
        congr 1
        norm_num
      exact hlogD85_bound.trans (h2.trans_eq h3)
    rw [show (-1 / 6 : ℝ) = -(1 / 6 : ℝ) by ring,
      show (-8 / 5 : ℝ) = -(8 / 5 : ℝ) by ring,
      Real.rpow_neg hLpos.le, Real.rpow_neg hlogD_pos.le]
    exact inv_anti₀ (by positivity) hpos
  have hH_rate_bound : (Real.log (Real.log H) / Real.log H) ^ 2 ≤ (Real.log D) ^ (-8 / 5 : ℝ) := by
    have hlogH_lo : (1 / 2 : ℝ) * Real.log D ≤ Real.log H := by
      have hlogH_ge : Real.log ((1 / 2 : ℝ) * (D : ℝ) * (Real.log D) ^ (-21 : ℝ)) ≤ Real.log H := by
        refine Real.log_le_log (by positivity) ?_
        calc
          (1 / 2 : ℝ) * (D : ℝ) * (Real.log D) ^ (-21 : ℝ)
              = (1 / 2 : ℝ) * ((D : ℝ) * (Real.log D) ^ (-20 : ℝ)) / Real.log D := by
                rw [show (-21 : ℝ) = (-20 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add hlogD_pos,
                  Real.rpow_neg_one]
                ring
          _ ≤ (1 / 2 : ℝ) * ((D : ℝ) * (Real.log D) ^ (-20 : ℝ)) / (d : ℝ) :=
                div_le_div₀ (by positivity) le_rfl hd_pos_r hd_le_logD
          _ ≤ (M : ℝ) / (d : ℝ) := div_le_div_of_nonneg_right hM_lo hd_pos_r.le
      have hlog_lhs :
          Real.log ((1 / 2 : ℝ) * (D : ℝ) * (Real.log D) ^ (-21 : ℝ)) =
            Real.log D - 21 * Real.log (Real.log D) - Real.log 2 := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) hD_pos_r.ne',
          one_div, Real.log_inv, Real.log_rpow hlogD_pos]
        ring
      have hlog2_le : Real.log 2 ≤ 1 := by
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsqrt_D : (100 : ℝ) ≤ Real.sqrt (Real.log D) := by
        calc
          (100 : ℝ) = Real.sqrt ((100 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (Real.log D) := Real.sqrt_le_sqrt (by linarith only [hlogD_ge10k])
      have hsq_D : Real.sqrt (Real.log D) ^ 2 = Real.log D := Real.sq_sqrt hlogD_pos.le
      have h21_le : 21 * Real.log (Real.log D) + Real.log 2 ≤ (1 / 2 : ℝ) * Real.log D := by
        have h1 := log_le_sqrt_mul_two hlogD_pos
        nlinarith only [h1, hsqrt_D, hsq_D, hlog2_le, Real.sqrt_nonneg (Real.log D)]
      linarith only [hlogH_ge, hlog_lhs, h21_le]
    have hlogH_hi : Real.log H ≤ Real.log D :=
      Real.log_le_log hH_pos ((div_le_self (Nat.cast_nonneg _) hd_ge1).trans hM_le_D)
    have hlogH_ge_1 : 1 ≤ Real.log H := by linarith only [hlogH_lo, hlogD_ge10k]
    have hloglogH_le : Real.log (Real.log H) ≤ Real.log (Real.log D) :=
      Real.log_le_log (by linarith only [hlogH_ge_1]) hlogH_hi
    have hloglogH_nn : 0 ≤ Real.log (Real.log H) := Real.log_nonneg hlogH_ge_1
    have hratio : Real.log (Real.log H) / Real.log H ≤ 20 * (Real.log D) ^ (-9 / 10 : ℝ) := by
      have h1 : Real.log (Real.log H) / Real.log H ≤
          Real.log (Real.log D) / ((1 / 2 : ℝ) * Real.log D) :=
        div_le_div₀ (Real.log_nonneg hlogD1) hloglogH_le (by positivity) hlogH_lo
      have h2 := log_le_rpow_tenth_mul_ten hlogD_pos
      calc
        Real.log (Real.log H) / Real.log H ≤ Real.log (Real.log D) / ((1 / 2 : ℝ) * Real.log D) := h1
        _ ≤ (10 * (Real.log D) ^ (1 / 10 : ℝ)) / ((1 / 2 : ℝ) * Real.log D) :=
            div_le_div_of_nonneg_right h2 (by positivity)
        _ = 20 * ((Real.log D) ^ (1 / 10 : ℝ) * (Real.log D) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]
            ring
        _ = 20 * (Real.log D) ^ (-9 / 10 : ℝ) := by
            rw [← Real.rpow_add hlogD_pos]
            congr 2
            norm_num
    have hsq1 : (Real.log (Real.log H) / Real.log H) ^ 2 ≤
        (20 * (Real.log D) ^ (-9 / 10 : ℝ)) ^ 2 := by
      have hnn : 0 ≤ Real.log (Real.log H) / Real.log H :=
        div_nonneg hloglogH_nn (by linarith only [hlogH_ge_1])
      exact pow_le_pow_left₀ hnn hratio 2
    have hsq2 : (20 * (Real.log D) ^ (-9 / 10 : ℝ)) ^ 2 = 400 * (Real.log D) ^ (-9 / 5 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((Real.log D) ^ (-9 / 10 : ℝ)) 2,
        ← Real.rpow_mul hlogD_pos.le]
      norm_num
    have h400_le : (400 : ℝ) ≤ (Real.log D) ^ (1 / 5 : ℝ) := by
      calc
        (400 : ℝ) = ((400 : ℝ) ^ 5) ^ (1 / 5 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        _ ≤ (Real.log D) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hlogD_400 (by norm_num)
    have hfinal : 400 * (Real.log D) ^ (-9 / 5 : ℝ) ≤ (Real.log D) ^ (-8 / 5 : ℝ) := by
      calc
        400 * (Real.log D) ^ (-9 / 5 : ℝ)
            ≤ (Real.log D) ^ (1 / 5 : ℝ) * (Real.log D) ^ (-9 / 5 : ℝ) :=
              mul_le_mul_of_nonneg_right h400_le (by positivity)
        _ = (Real.log D) ^ (-8 / 5 : ℝ) := by
              rw [← Real.rpow_add hlogD_pos]
              congr 1
              norm_num
    exact hsq1.trans (hsq2 ▸ hfinal)
  have hT_rate_bound : (Real.log T) ^ (-1 / 50 : ℝ) ≤ (Real.log D) ^ (-8 / 5 : ℝ) := by
    have hpos : (Real.log D) ^ (8 / 5 : ℝ) ≤ (Real.log T) ^ (1 / 50 : ℝ) := by
      have h1 : (1 / 2 : ℝ) * (Real.log X) ^ (1 / 50 : ℝ) ≤ ((1 / 2 : ℝ) * Real.log X) ^ (1 / 50 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hLpos.le]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc
          (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 2 : ℝ) ^ (1 / 50 : ℝ) := by
            have hinv : (2 : ℝ) ^ (1 / 50 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            have h2pos : 0 < (2 : ℝ) ^ (1 / 50 : ℝ) := by positivity
            simpa only [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), one_div] using
              inv_anti₀ h2pos hinv
      have h2 : ((1 / 2 : ℝ) * Real.log X) ^ (1 / 50 : ℝ) ≤ (Real.log T) ^ (1 / 50 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlogT_lo (by norm_num)
      have h3 : (Real.log X) ^ (1 / 100 : ℝ) ≤ (Real.log X) ^ (1 / 50 - 1 / 1000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      have h4 : 8 * (Real.log X) ^ (1 / 1000 : ℝ) ≤
          (Real.log X) ^ (1 / 50 - 1 / 1000 : ℝ) * (Real.log X) ^ (1 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_right (hL_100.trans h3) (by positivity)
      have h5 : (Real.log X) ^ (1 / 50 - 1 / 1000 : ℝ) * (Real.log X) ^ (1 / 1000 : ℝ) =
          (Real.log X) ^ (1 / 50 : ℝ) := by
        rw [← Real.rpow_add hLpos]
        congr 1
        norm_num
      have h6 : 4 * (Real.log X) ^ (1 / 1000 : ℝ) ≤ (1 / 2 : ℝ) * (Real.log X) ^ (1 / 50 : ℝ) := by
        linarith only [h4, h5]
      exact hlogD85_bound.trans (h6.trans (h1.trans h2))
    rw [show (-1 / 50 : ℝ) = -(1 / 50 : ℝ) by ring,
      show (-8 / 5 : ℝ) = -(8 / 5 : ℝ) by ring,
      Real.rpow_neg hlogT_pos.le, Real.rpow_neg hlogD_pos.le]
    exact inv_anti₀ (by positivity) hpos
  exact ⟨hL1, hT_exp, hy'_ge2, hy'_le_T, hy_ge1, hH_ge10, hH_le_T, hlogD1, hlogT1,
    hq'_div_H, h1_div_H, hq'_log_bound, h_dist_gap, hL_16_bound, hH_rate_bound, hT_rate_bound⟩

end NonprincipalCharRateAux

theorem Conjectures.Erdos.AdjacentSmoothLogpowerNonprincipalCharacterRate : (by
  classical
  exact ∀ (rho : ℝ → ℝ) (A : ℕ), 10000 ≤ A →
    (∀ u, rho u ∈ Set.Icc (0 : ℝ) 1) →
    let largestPrime (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)
    let smoothIndicator (y : ℝ) (n : ℕ) : ℝ := if (largestPrime n : ℝ) ≤ y then 1 else 0
    let cutoffU (X : ℝ) : ℝ := Real.log (Real.log X)
    let graphScale (A : ℕ) (X : ℝ) : ℝ := (Real.log X) ^ (1 / (A : ℝ))
    let AppendixWindow (A : ℕ) (X u Z : ℝ) (D : ℕ) : Prop :=
      u ∈ Set.Icc (1 : ℝ) (cutoffU X) ∧ 0 < Z ∧ 0 < D ∧
        |Real.log (Z/X)| ≤ 104 * graphScale A X ∧
        (1/2 : ℝ) * (graphScale A X) ^ (199/200 : ℝ) ≤ Real.log D ∧
        Real.log D ≤ 2 * graphScale A X
    let shortOpen {R : Type} [AddCommMonoid R] (f : ℕ → R) (x h : ℝ) : R :=
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, f n
    let frozenCenteredLabel (X u : ℝ) (n : ℕ) : ℝ :=
      smoothIndicator (X ^ (1/u)) n - rho u
    let subdivisionLength (D : ℕ) : ℕ := ⌊(D : ℝ) * (Real.log D) ^ (-20 : ℝ)⌋₊
    let characterWindowMean (X u Z : ℝ) (D q d : ℕ)
        (χ : DirichletCharacter ℂ (q / d)) : ℝ :=
      let T := Z / d
      let H := (subdivisionLength D : ℝ) / d
      (∫ s in T..(2*T), ‖shortOpen
        (fun n => (frozenCenteredLabel X u n : ℂ) * χ (n : ZMod (q / d))) s H‖) / (T * H)
    let CharacterRate (A : ℕ) (principal : Bool) : Prop :=
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in Filter.atTop, ∀ (u Z : ℝ) (D : ℕ), AppendixWindow A X u Z D →
        ∀ q d : ℕ, 0 < q → (q : ℝ) ≤ Real.sqrt (Real.log D) → 0 < d → d ∣ q →
        ∀ χ : DirichletCharacter ℂ (q / d), (χ = 1 ↔ principal = true) →
          characterWindowMean X u Z D q d χ ≤ K * (Real.log D) ^ (-4/5 : ℝ)
    let fordBoundary (C : ℝ) : Prop :=
      ∀ t : ℝ, 3 ≤ |t| → ∀ a ∈ Set.Ioc (0 : ℝ) 1,
        let s : ℂ := 1 + (t : ℂ) * Complex.I
        ‖HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s - (a : ℂ) ^ (-s)‖ ≤
          C * Real.log (3 + |t|) ^ (2/3 : ℝ)
    let EulerPointBound : Prop :=
      ∃ K : ℝ, 0 < K ∧
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (C Z : ℝ),
          2 ≤ q → χ ≠ 1 → 1 ≤ C → fordBoundary C → 1 ≤ Real.log Z → ∀ t : ℝ, |t| ≤ Z →
          ‖DirichletCharacter.LFunction χ (1 + ((1 / Real.log Z : ℝ) : ℂ) +
            (t : ℂ) * Complex.I)‖ ≤ K * C * (1 + Real.log (q : ℝ) +
              (Real.log (3 + Z)) ^ (2/3 : ℝ))
    let FordTheoremOneBoundary : Prop := ∃ C : ℝ, 1 ≤ C ∧ fordBoundary C
    let primeTwist (n : ℕ) (t : ℝ) : ℂ := ((n : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)
    let SharpEulerComparison : Prop :=
      ∃ K : ℝ, 0 < K ∧ ∀ (Z : ℝ), Real.exp 1 ≤ Z →
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
          |(∑ p ∈ Nat.primesLE ⌊Z⌋₊, (χ (p : ZMod q) * primeTwist p t).re / (p : ℝ)) -
            Real.log ‖DirichletCharacter.LFunction χ (1 + ((1 / Real.log Z : ℝ) : ℂ) +
              (t : ℂ) * Complex.I)‖| ≤ K
    let PrimeMertensBounds : Prop :=
      ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, 2 ≤ x → x ≤ y →
        |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p) - Real.log (Real.log x)| ≤ K ∧
        (∏ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ => x ≤ (p : ℝ)), (1 - (1 : ℝ) / p)) ≤
          K * Real.log x / Real.log y ∧
        (∑ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ => x < (p : ℝ)), (1 : ℝ) / p) ≤
          Real.log (Real.log y / Real.log x) + K
    let IsMultiplicative {R : Type} [Monoid R] (f : ℕ → R) : Prop :=
      f 1 = 1 ∧ ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m*n) = f m * f n
    let shortClosed {R : Type} [AddCommMonoid R] (f : ℕ → R) (x h : ℝ) : R :=
      ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x+h⌋₊, f n
    let pretentiousDistance (f : ℕ → ℂ) (X t : ℝ) : ℝ :=
      ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - (f p * primeTwist p t).re) / (p : ℝ)
    let minPretentiousDistance (f : ℕ → ℂ) (X : ℝ) : ℝ :=
      sInf ((fun t => pretentiousDistance f X t) '' Set.Icc (-X) X)
    let MRTTheoremAOne : Prop :=
      ∃ C : ℝ, 0 < C ∧ ∀ (f : ℕ → ℂ), IsMultiplicative f →
        (∀ n, 0 < n → ‖f n‖ ≤ 1) → ∀ X h : ℝ, 10 ≤ h → h ≤ X →
        let M := minPretentiousDistance f X
        (∫ x in X..(2*X), ‖shortClosed f x h / (h : ℂ)‖^2) / X ≤
          C * (Real.exp (-M) + (Real.log (Real.log h) / Real.log h)^2 +
            (Real.log X) ^ (-1/50 : ℝ))
    EulerPointBound → FordTheoremOneBoundary → SharpEulerComparison → PrimeMertensBounds → MRTTheoremAOne → CharacterRate A false) := by
  classical
  intro rho A hA hrho
  dsimp only
  intro hEuler hFord hSharp hMertens hMRT
  rcases hEuler with ⟨KE, hKE, hEul⟩
  rcases hFord with ⟨CF, hCF, hFordBd⟩
  rcases hSharp with ⟨KS, hKS, hShp⟩
  rcases hMertens with ⟨KM, hKM, hMert⟩
  rcases hMRT with ⟨CMRT, hCMRT, hMR⟩
  let KE' : ℝ := max KE 1
  have hKE' : 1 ≤ KE' := le_max_right _ _
  let C₀ : ℝ := max 1 (2 * KM + KS + Real.log (3 * KE' * CF))
  have hC₀ : 1 ≤ C₀ := le_max_left _ _
  obtain ⟨X₀, hX₀⟩ := NonprincipalCharRateAux.appendix_nonprincipal_bounds A hA C₀ hC₀
  refine ⟨Real.sqrt (3 * CMRT) + 2, by positivity, ?_⟩
  refine Filter.eventually_atTop.mpr ⟨X₀, ?_⟩
  intro X hX u Z D hWin q d hq hq_sqrt hd hdq χ hχ_iff
  rcases hWin with ⟨hu, hZ, hD, hZX, hDlo, hDhi⟩
  have hχ : χ ≠ 1 := by
    intro h
    exact Bool.noConfusion (hχ_iff.mp h)
  let q' : ℕ := q / d
  have hq' : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
  have : NeZero q' := ⟨hq'.ne'⟩
  have hq'2 : 2 ≤ q' := NonprincipalCharRateAux.two_le_of_ne_one hq' hχ
  obtain ⟨hlogX1, hT_exp, hy'_ge2, hy'_le_T, hy_ge1, hH_ge10, hH_le_T, hlogD1, hlogT1,
    hq'_div_H, h1_div_H, hq'_log_bound, h_dist_gap, hL_16_bound, hH_rate_bound, hT_rate_bound⟩ :=
    hX₀ X hX u Z D hu hZ hD hZX hDlo hDhi q d hq hq_sqrt hd hdq
  let M : ℕ := ⌊(D : ℝ) * (Real.log D) ^ (-20 : ℝ)⌋₊
  let T : ℝ := Z / (d : ℝ)
  let H : ℝ := (M : ℝ) / (d : ℝ)
  let y : ℝ := X ^ (1 / u)
  let y' : ℝ := min y T
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT_exp
  have hH_pos : 0 < H := by linarith only [hH_ge10]
  have hlogD_pos : 0 < Real.log D := by linarith only [hlogD1]
  let f : ℕ → ℂ := fun n =>
    (if ((max (1 : ℕ) (n.primeFactors.sup id) : ℕ) : ℝ) ≤ y then (1 : ℂ) else 0) *
      χ (n : ZMod q')
  have hf_mult : f 1 = 1 ∧ ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n := by
    refine ⟨?_, ?_⟩
    · dsimp [f]
      have hmax1 : ((max (1 : ℕ) ((1 : ℕ).primeFactors.sup id) : ℕ) : ℝ) = 1 := by
        rw [Nat.primeFactors_one, Finset.sup_empty, Nat.bot_eq_zero, max_eq_left (Nat.zero_le 1),
          Nat.cast_one]
      have h1 : ((max (1 : ℕ) ((1 : ℕ).primeFactors.sup id) : ℕ) : ℝ) ≤ y := hmax1.le.trans hy_ge1
      simp only [h1, ↓reduceIte, Nat.cast_one, map_one, mul_one]
    · intro m n hm hn _
      dsimp [f]
      have hsm := NonprincipalCharRateAux.smoothIndicator_mul y hm hn
      have hsm_c :
          (if ((max (1 : ℕ) ((m * n).primeFactors.sup id) : ℕ) : ℝ) ≤ y then (1 : ℂ) else 0) =
            (if ((max (1 : ℕ) (m.primeFactors.sup id) : ℕ) : ℝ) ≤ y then (1 : ℂ) else 0) *
              (if ((max (1 : ℕ) (n.primeFactors.sup id) : ℕ) : ℝ) ≤ y then (1 : ℂ) else 0) := by
        simpa only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
          Complex.ofReal_mul] using congrArg Complex.ofReal hsm
      rw [hsm_c, Nat.cast_mul, map_mul]
      ring
  have hf_norm : ∀ n, ‖f n‖ ≤ 1 := by
    intro n
    dsimp [f]
    rw [norm_mul]
    have hsm : ‖if ((max (1 : ℕ) (n.primeFactors.sup id) : ℕ) : ℝ) ≤ y then (1 : ℂ) else 0‖ ≤ 1 := by
      split_ifs <;> norm_num
    exact (mul_le_of_le_one_left (norm_nonneg _) hsm).trans (χ.norm_le_one _)
  let twist : ℕ → ℝ → ℂ := fun n t => ((n : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)
  let pDist : ℝ → ℝ := fun t =>
    ∑ p ∈ Nat.primesLE ⌊T⌋₊, (1 - (f p * twist p t).re) / (p : ℝ)
  have hpDist_bound : ∀ t ∈ Set.Icc (-T) T, (1 / 6 : ℝ) * Real.log (Real.log X) ≤ pDist t := by
    intro t ht
    have htabs : |t| ≤ T := abs_le.mpr ht
    let P_T : Finset ℕ := Nat.primesLE ⌊T⌋₊
    let P_hi : Finset ℕ := P_T.filter (fun p => y' < (p : ℝ))
    let P_lo : Finset ℕ := P_T.filter (fun p => ¬ (y' < (p : ℝ)))
    have h_part_sum (g : ℕ → ℝ) : ∑ p ∈ P_T, g p = (∑ p ∈ P_hi, g p) + ∑ p ∈ P_lo, g p :=
      (Finset.sum_filter_add_sum_filter_not P_T (fun p => y' < (p : ℝ)) g).symm
    have hp_val_lo (p : ℕ) (hp : p ∈ P_lo) : f p = χ (p : ZMod q') := by
      rcases Finset.mem_filter.mp hp with ⟨hpT, hpnot⟩
      have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hpT
      have hple : (p : ℝ) ≤ y' := le_of_not_gt hpnot
      have hply : ((max (1 : ℕ) (p.primeFactors.sup id) : ℕ) : ℝ) ≤ y := by
        rw [NonprincipalCharRateAux.largestPrime_prime hp_prime]
        exact hple.trans (min_le_left y T)
      dsimp [f]
      simp only [hply, ↓reduceIte, one_mul]
    have hp_val_hi (p : ℕ) (hp : p ∈ P_hi) : f p = 0 := by
      rcases Finset.mem_filter.mp hp with ⟨hpT, hpgt⟩
      have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hpT
      have hp_leT : (p : ℝ) ≤ T := by
        have h1 : p ≤ ⌊T⌋₊ := Nat.le_of_mem_primesLE hpT
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hT_pos.le)
      have hy_lt_p : y < (p : ℝ) := by
        by_contra hle
        have hpy : (p : ℝ) ≤ y := not_lt.mp hle
        have hpy' : (p : ℝ) ≤ y' := le_min hpy hp_leT
        linarith only [hpgt, hpy']
      have hnly : ¬ (((max (1 : ℕ) (p.primeFactors.sup id) : ℕ) : ℝ) ≤ y) := by
        rw [NonprincipalCharRateAux.largestPrime_prime hp_prime]
        exact not_le_of_gt hy_lt_p
      dsimp [f]
      simp only [hnly, ↓reduceIte, zero_mul]
    have hpDist_eq :
        pDist t =
          (∑ p ∈ P_T, (1 : ℝ) / p) -
            (∑ p ∈ P_T, (χ (p : ZMod q') * twist p t).re / (p : ℝ)) +
            (∑ p ∈ P_hi, (χ (p : ZMod q') * twist p t).re / (p : ℝ)) := by
      dsimp [pDist]
      rw [h_part_sum (fun p => (1 - (f p * twist p t).re) / (p : ℝ)),
        h_part_sum (fun p => (1 : ℝ) / p),
        h_part_sum (fun p => (χ (p : ZMod q') * twist p t).re / (p : ℝ))]
      have hsum_hi :
          ∑ p ∈ P_hi, (1 - (f p * twist p t).re) / (p : ℝ) = ∑ p ∈ P_hi, (1 : ℝ) / p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [hp_val_hi p hp, zero_mul, Complex.zero_re, sub_zero]
      have hsum_lo :
          ∑ p ∈ P_lo, (1 - (f p * twist p t).re) / (p : ℝ) =
            (∑ p ∈ P_lo, (1 : ℝ) / p) -
              ∑ p ∈ P_lo, (χ (p : ZMod q') * twist p t).re / (p : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [hp_val_lo p hp, sub_div]
      rw [hsum_hi, hsum_lo]
      ring
    have h2_le_T : 2 ≤ T := by
      linarith [Real.exp_one_gt_d9, hT_exp]
    have hMertT := (hMert T T h2_le_T le_rfl).1
    have hMert_hi := (hMert y' T hy'_ge2 hy'_le_T).2.2
    have hS1_lo : Real.log (Real.log T) - KM ≤ ∑ p ∈ P_T, (1 : ℝ) / p := by
      exact (abs_le.mp hMertT).1 |> fun h => by linarith
    have hS3_lo :
        -Real.log (Real.log T / Real.log y') - KM ≤
          ∑ p ∈ P_hi, (χ (p : ZMod q') * twist p t).re / (p : ℝ) := by
      have hterm :
          -∑ p ∈ P_hi, (1 : ℝ) / p ≤
            ∑ p ∈ P_hi, (χ (p : ZMod q') * twist p t).re / (p : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).pos
        have hre_le : -(1 : ℝ) ≤ (χ (p : ZMod q') * twist p t).re := by
          have hnorm : ‖χ (p : ZMod q') * twist p t‖ ≤ 1 := by
            rw [norm_mul, NonprincipalCharRateAux.norm_primeTwist
              (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).pos t, mul_one]
            exact χ.norm_le_one _
          exact (abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)).1
        rw [← neg_div]
        exact div_le_div_of_nonneg_right hre_le hp_pos.le
      have hM3 : -(Real.log (Real.log T / Real.log y') + KM) ≤ -∑ p ∈ P_hi, (1 : ℝ) / p :=
        neg_le_neg hMert_hi
      linarith only [hterm, hM3]
    have hEul_app := hEul q' χ CF T hq'2 hχ hCF hFordBd hlogT1 t htabs
    have hShp_app := hShp T hT_exp q' χ t
    have hL_bound_rhs :
        ‖DirichletCharacter.LFunction χ (1 + ((1 / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          3 * KE' * CF * (Real.log (3 + T)) ^ (2 / 3 : ℝ) := by
      have h1 : KE ≤ KE' := le_max_left _ _
      have hW_pos : 0 < Real.log (3 + T) := by
        have hWT : Real.log T ≤ Real.log (3 + T) := Real.log_le_log hT_pos (by linarith only [hT_pos])
        linarith only [hlogT1, hWT]
      have hq'_ge1 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'
      have hterm_nn : 0 ≤ 1 + Real.log (q' : ℝ) + (Real.log (3 + T)) ^ (2 / 3 : ℝ) := by
        have hlogq : 0 ≤ Real.log (q' : ℝ) := Real.log_nonneg hq'_ge1
        have hW_nn : 0 ≤ (Real.log (3 + T)) ^ (2 / 3 : ℝ) :=
          Real.rpow_nonneg (Real.log_nonneg (by linarith only [hT_pos])) _
        linarith only [hlogq, hW_nn]
      calc
        ‖DirichletCharacter.LFunction χ _‖
            ≤ KE * CF * (1 + Real.log (q' : ℝ) + (Real.log (3 + T)) ^ (2 / 3 : ℝ)) := hEul_app
        _ ≤ KE' * CF * (1 + Real.log (q' : ℝ) + (Real.log (3 + T)) ^ (2 / 3 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (by linarith only [hCF])) hterm_nn
        _ ≤ KE' * CF * (3 * (Real.log (3 + T)) ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hq'_log_bound (by positivity)
        _ = 3 * KE' * CF * (Real.log (3 + T)) ^ (2 / 3 : ℝ) := by ring
    have h3T_ge1 : (1 : ℝ) ≤ 3 * KE' * CF * (Real.log (3 + T)) ^ (2 / 3 : ℝ) := by
      have hW1 : 1 ≤ (Real.log (3 + T)) ^ (2 / 3 : ℝ) := by
        have hWT : Real.log T ≤ Real.log (3 + T) := Real.log_le_log hT_pos (by linarith only [hT_pos])
        exact Real.one_le_rpow (hlogT1.trans hWT) (by norm_num)
      have hKECF : (1 : ℝ) ≤ KE' * CF := by nlinarith only [hKE', hCF]
      nlinarith only [hKECF, hW1]
    have hlogL :
        Real.log ‖DirichletCharacter.LFunction χ
            (1 + ((1 / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          Real.log (3 * KE' * CF) + (2 / 3 : ℝ) * Real.log (Real.log (3 + T)) := by
      have hle := NonprincipalCharRateAux.log_le_of_nonneg_le (norm_nonneg _) h3T_ge1 hL_bound_rhs
      have hW_pos : 0 < Real.log (3 + T) := by
        have hWT : Real.log T ≤ Real.log (3 + T) := Real.log_le_log hT_pos (by linarith only [hT_pos])
        linarith only [hlogT1, hWT]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hW_pos] at hle
      exact hle
    have hS2_hi :
        ∑ p ∈ P_T, (χ (p : ZMod q') * twist p t).re / (p : ℝ) ≤
          KS + Real.log (3 * KE' * CF) + (2 / 3 : ℝ) * Real.log (Real.log (3 + T)) := by
      have h1 := (abs_le.mp hShp_app).2
      linarith only [h1, hlogL]
    have hlogT_div_y' :
        Real.log (Real.log T / Real.log y') = Real.log (Real.log T) - Real.log (Real.log y') := by
      have hlogy'_pos : 0 < Real.log y' := by
        have h1 : (1 : ℝ) < 2 := by norm_num
        exact lt_of_lt_of_le (Real.log_pos h1) (Real.log_le_log (by norm_num) hy'_ge2)
      exact Real.log_div (by linarith only [hlogT1]) hlogy'_pos.ne'
    have hC₀_le : 2 * KM + KS + Real.log (3 * KE' * CF) ≤ C₀ := le_max_right _ _
    rw [hpDist_eq]
    rw [hlogT_div_y'] at hS3_lo
    linarith only [hS1_lo, hS2_hi, hS3_lo, hC₀_le, h_dist_gap]
  let minDist : ℝ := sInf (pDist '' Set.Icc (-T) T)
  have hminDist : (1 / 6 : ℝ) * Real.log (Real.log X) ≤ minDist := by
    refine le_csInf ?_ ?_
    · exact ⟨pDist 0, 0, ⟨by linarith only [hT_pos], by linarith only [hT_pos]⟩, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hpDist_bound t ht
  have hexp_min : Real.exp (-minDist) ≤ (Real.log D) ^ (-8 / 5 : ℝ) := by
    have h1 : Real.exp (-minDist) ≤ Real.exp (-(1 / 6 : ℝ) * Real.log (Real.log X)) :=
      Real.exp_le_exp.mpr (by linarith only [hminDist])
    have hLpos : 0 < Real.log X := by linarith only [hlogX1]
    have h2 : Real.exp (-(1 / 6 : ℝ) * Real.log (Real.log X)) = (Real.log X) ^ (-1 / 6 : ℝ) := by
      rw [Real.rpow_def_of_pos hLpos]
      congr 1
      ring
    exact h1.trans (h2 ▸ hL_16_bound)
  have hMRT_app :
      (∫ s in T..(2 * T), ‖(∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n) / (H : ℂ)‖ ^ 2) / T ≤
        3 * CMRT * (Real.log D) ^ (-8 / 5 : ℝ) := by
    have hbase := hMR f ⟨hf_mult.1, hf_mult.2⟩ (fun n _ => hf_norm n) T H hH_ge10 hH_le_T
    have hrhs :
        CMRT * (Real.exp (-minDist) + (Real.log (Real.log H) / Real.log H) ^ 2 +
            (Real.log T) ^ (-1 / 50 : ℝ)) ≤
          CMRT * ((Real.log D) ^ (-8 / 5 : ℝ) + (Real.log D) ^ (-8 / 5 : ℝ) +
            (Real.log D) ^ (-8 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hexp_min hH_rate_bound) hT_rate_bound)
        hCMRT.le
    refine hbase.trans (hrhs.trans_eq ?_)
    ring
  have hclosed_eq (s : ℝ) :
      ‖(∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n) / (H : ℂ)‖ =
        ‖∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n‖ / H := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hH_pos.le]
  have hMRT_real :
      (∫ s in T..(2 * T), (‖∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n‖ / H) ^ 2) / T ≤
        3 * CMRT * (Real.log D) ^ (-8 / 5 : ℝ) := by
    simpa only [hclosed_eq] using hMRT_app
  obtain ⟨hint1, hint2⟩ := NonprincipalCharRateAux.intervalIntegrable_shortClosed_norm_div
    f hf_norm (by linarith only [hT_pos] : T ≤ 2 * T) hH_pos
  have hL1_closed :
      (∫ s in T..(2 * T), ‖∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n‖) / (T * H) ≤
        Real.sqrt (3 * CMRT) * (Real.log D) ^ (-4 / 5 : ℝ) := by
    have hcs := NonprincipalCharRateAux.mean_le_sqrt_mean_sq hT_pos
      (fun s _ => div_nonneg (norm_nonneg _) hH_pos.le) hint1 hint2
    have hsqrt_rhs :
        Real.sqrt ((∫ s in T..(2 * T), (‖∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n‖ / H) ^ 2) / T) ≤
          Real.sqrt (3 * CMRT) * (Real.log D) ^ (-4 / 5 : ℝ) := by
      calc
        Real.sqrt ((∫ s in T..(2 * T), (‖∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n‖ / H) ^ 2) / T)
            ≤ Real.sqrt (3 * CMRT * (Real.log D) ^ (-8 / 5 : ℝ)) :=
              Real.sqrt_le_sqrt hMRT_real
        _ = Real.sqrt (3 * CMRT) * Real.sqrt ((Real.log D) ^ (-8 / 5 : ℝ)) :=
              Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (3 * CMRT) * (Real.log D) ^ (-4 / 5 : ℝ) := by
              congr 1
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlogD_pos.le]
              congr 1
              norm_num
    have hlhs_eq :
        (∫ s in T..(2 * T), ‖∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n‖ / H) / T =
          (∫ s in T..(2 * T), ‖∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n‖) / (T * H) := by
      rw [intervalIntegral.integral_div, div_div, mul_comm H T]
    rw [hlhs_eq] at hcs
    exact hcs.trans hsqrt_rhs
  let labelFn : ℕ → ℂ := fun n =>
    (((if ((max (1 : ℕ) (n.primeFactors.sup id) : ℕ) : ℝ) ≤ y then (1 : ℝ) else 0) - rho u : ℝ) : ℂ) *
      χ (n : ZMod q')
  have hlabel_norm : ∀ n, ‖labelFn n‖ ≤ 1 := by
    intro n
    dsimp [labelFn]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hru := hrho u
    have habs :
        |(if ((max (1 : ℕ) (n.primeFactors.sup id) : ℕ) : ℝ) ≤ y then (1 : ℝ) else 0) - rho u| ≤ 1 := by
      split_ifs
      · exact abs_le.mpr ⟨by linarith only [hru.2], by linarith only [hru.1]⟩
      · exact abs_le.mpr ⟨by linarith only [hru.2], by linarith only [hru.1]⟩
    exact (mul_le_of_le_one_left (norm_nonneg _) habs).trans (χ.norm_le_one _)
  have hpt_open (s : ℝ) (hs : 0 ≤ s) :
      ‖∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + H⌋₊, labelFn n‖ ≤
        ‖∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n‖ + (1 + (q' : ℝ)) := by
    have hdecomp :
        ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + H⌋₊, labelFn n =
          (∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + H⌋₊, f n) -
            (rho u : ℂ) * ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + H⌋₊, χ (n : ZMod q') := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [labelFn, f]
      rw [Complex.ofReal_sub, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
      ring
    rw [hdecomp]
    have hrho_abs : ‖(rho u : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hru := hrho u
      exact abs_le.mpr ⟨by linarith only [hru.1], hru.2⟩
    have hchar_sum :
        ‖(rho u : ℂ) * ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + H⌋₊, χ (n : ZMod q')‖ ≤ (q' : ℝ) := by
      rw [norm_mul]
      calc
        ‖(rho u : ℂ)‖ * ‖∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + H⌋₊, χ (n : ZMod q')‖
            ≤ 1 * (q' : ℝ) :=
              mul_le_mul hrho_abs (NonprincipalCharRateAux.norm_sum_Ioc_dirichlet_le hq' χ hχ _ _)
                (norm_nonneg _) zero_le_one
        _ = (q' : ℝ) := one_mul _
    have hopen_f := NonprincipalCharRateAux.norm_shortOpen_le_shortClosed_add_one f hf_norm (H := H) hs
    refine (norm_sub_le _ _).trans ?_
    linarith only [hopen_f, hchar_sum]
  have hint_open :
      IntervalIntegrable
        (fun s : ℝ => ‖∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + H⌋₊, labelFn n‖)
        MeasureTheory.volume T (2 * T) :=
    NonprincipalCharRateAux.intervalIntegrable_shortOpen_norm labelFn 1 zero_le_one hlabel_norm
      (by linarith only [hT_pos])
  have hint_closed :
      IntervalIntegrable (fun s : ℝ => ‖∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n‖)
        MeasureTheory.volume T (2 * T) := by
    have hmul := hint1.const_mul H
    convert hmul using 1
    ext s
    field_simp [hH_pos.ne']
  have hint_rhs_fn :
      IntervalIntegrable
        (fun s : ℝ => ‖∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n‖ + (1 + (q' : ℝ)))
        MeasureTheory.volume T (2 * T) :=
    hint_closed.add intervalIntegrable_const
  have hint_mono := intervalIntegral.integral_mono_on (by linarith only [hT_pos]) hint_open hint_rhs_fn
    fun s hs => hpt_open s (by linarith only [hT_pos, hs.1])
  have hint_sum_eq :
      ∫ s in T..(2 * T), (‖∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n‖ + (1 + (q' : ℝ))) =
        (∫ s in T..(2 * T), ‖∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n‖) + T * (1 + (q' : ℝ)) := by
    rw [intervalIntegral.integral_add hint_closed intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, show 2 * T - T = T by ring]
  have hTH_pos : 0 < T * H := mul_pos hT_pos hH_pos
  have hfinal_div :
      (∫ s in T..(2 * T), ‖∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + H⌋₊, labelFn n‖) / (T * H) ≤
        (∫ s in T..(2 * T), ‖∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n‖) / (T * H) +
          (1 / H + (q' : ℝ) / H) := by
    rw [div_le_iff₀ hTH_pos]
    calc
      ∫ s in T..(2 * T), ‖∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + H⌋₊, labelFn n‖
          ≤ (∫ s in T..(2 * T), ‖∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n‖) + T * (1 + (q' : ℝ)) :=
            hint_mono.trans_eq hint_sum_eq
      _ = ((∫ s in T..(2 * T), ‖∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n‖) / (T * H) +
            (1 / H + (q' : ℝ) / H)) * (T * H) := by
            field_simp [hT_pos.ne', hH_pos.ne']
  change (∫ s in T..(2 * T), ‖∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + H⌋₊, labelFn n‖) / (T * H) ≤
    (Real.sqrt (3 * CMRT) + 2) * (Real.log D) ^ (-4 / 5 : ℝ)
  calc
    (∫ s in T..(2 * T), ‖∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + H⌋₊, labelFn n‖) / (T * H)
        ≤ (∫ s in T..(2 * T), ‖∑ n ∈ Finset.Icc ⌈s⌉₊ ⌊s + H⌋₊, f n‖) / (T * H) +
            (1 / H + (q' : ℝ) / H) := hfinal_div
    _ ≤ Real.sqrt (3 * CMRT) * (Real.log D) ^ (-4 / 5 : ℝ) +
          ((Real.log D) ^ (-4 / 5 : ℝ) + (Real.log D) ^ (-4 / 5 : ℝ)) := by
          exact add_le_add hL1_closed (add_le_add h1_div_H hq'_div_H)
    _ = (Real.sqrt (3 * CMRT) + 2) * (Real.log D) ^ (-4 / 5 : ℝ) := by ring
