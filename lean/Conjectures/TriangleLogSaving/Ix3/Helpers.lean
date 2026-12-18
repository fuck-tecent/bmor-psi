import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

lemma ix3_ix2 :
    ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ S : Set ℝ, MeasurableSet S →
        S ⊆ Set.Icc (1 / 100 : ℝ) (1 / 50) → η ≤ (MeasureTheory.volume S).toReal →
        ∀ h ∈ Set.Icc (0 : ℝ) (1 / 100),
          ∃ u v : ℕ → ℝ, (∀ j < N, u j ∈ S ∧ v j ∈ S) ∧
            (∑ j ∈ Finset.range N, (u j - v j)) = h ∧
            (∀ r ≤ N, |∑ j ∈ Finset.range r, (u j - v j)| ≤ 1 / 50) := by
  intro η hη
  let K : ℕ := Nat.ceil ((1 / 50 : ℝ) / η) + 1
  let N : ℕ := K.factorial
  have hK1 : 1 ≤ K := by omega
  have hN1 : 1 ≤ N := Nat.factorial_pos K
  have hKN : K ≤ N := Nat.self_le_factorial K
  have hK_gt : (1 / 50 : ℝ) < ((K + 1 : ℕ) : ℝ) * η := by
    have hceil : (1 / 50 : ℝ) / η ≤ (Nat.ceil ((1 / 50 : ℝ) / η) : ℝ) :=
      Nat.le_ceil ((1 / 50 : ℝ) / η)
    have hlt : (1 / 50 : ℝ) / η < ((K + 1 : ℕ) : ℝ) := by
      have : (Nat.ceil ((1 / 50 : ℝ) / η) : ℝ) < ((K + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((1 / 50 : ℝ) / η) < K + 1)
      linarith
    exact (div_lt_iff₀ hη).mp hlt
  refine ⟨N, hN1, ?_⟩
  intro S hSm hSsub hSvol h hh
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  let δ : ℝ := h / (N : ℝ)
  have hδ0 : 0 ≤ δ := div_nonneg hh.1 (le_of_lt hN_pos)
  let T : ℕ → Set ℝ := fun j => (fun x : ℝ => x + (j : ℝ) * δ) '' S
  have hT_pre : ∀ j : ℕ, T j = (fun y : ℝ => y + (-(j : ℝ) * δ)) ⁻¹' S := by
    intro j
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [Set.mem_preimage, add_assoc] using hx
    · intro hy
      refine ⟨y + (-(j : ℝ) * δ), hy, ?_⟩
      ring
  have hT_meas : ∀ j : ℕ, MeasurableSet (T j) := by
    intro j
    rw [hT_pre j]
    exact hSm.preimage (measurable_id.add_const _)
  have hT_vol : ∀ j : ℕ, MeasureTheory.volume (T j) = MeasureTheory.volume S := by
    intro j
    rw [hT_pre j]
    exact MeasureTheory.measure_preimage_add_right MeasureTheory.volume (-(j : ℝ) * δ) S
  have hT_sub : ∀ j ∈ Finset.range (K + 1), T j ⊆ Set.Icc (1 / 100 : ℝ) (3 / 100) := by
    intro j hj y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hxI := hSsub hx
    have hjK : j ≤ K := by
      rw [Finset.mem_range] at hj
      omega
    have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans hjK hKN
    have hjδ_nonneg : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg j) hδ0
    have hjδ_le : (j : ℝ) * δ ≤ 1 / 100 := by
      have h1 : (j : ℝ) * δ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right hjN hδ0
      have h2 : (N : ℝ) * δ = h := by
        dsimp [δ]
        field_simp [hN_ne]
      linarith [hh.2]
    constructor <;> linarith [hxI.1, hxI.2]
  have hinter : ∃ i ∈ Finset.range (K + 1), ∃ j ∈ Finset.range (K + 1),
      i ≠ j ∧ (T i ∩ T j).Nonempty := by
    by_contra hnone
    push Not at hnone
    have hpd : (Finset.range (K + 1) : Set ℕ).PairwiseDisjoint T := by
      intro i hi j hj hij
      rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
      exact hnone i hi j hj hij
    have hvol_union :
        MeasureTheory.volume (⋃ j ∈ Finset.range (K + 1), T j) =
          ∑ j ∈ Finset.range (K + 1), MeasureTheory.volume (T j) :=
      MeasureTheory.measure_biUnion_finset hpd (fun j _ => hT_meas j)
    have hvol_le :
        MeasureTheory.volume (⋃ j ∈ Finset.range (K + 1), T j) ≤
          MeasureTheory.volume (Set.Icc (1 / 100 : ℝ) (3 / 100)) := by
      apply MeasureTheory.measure_mono
      intro y hy
      rcases Set.mem_iUnion₂.mp hy with ⟨j, hj, hyj⟩
      exact hT_sub j hj hyj
    have hvol_sum :
        ∑ j ∈ Finset.range (K + 1), MeasureTheory.volume (T j) =
          ((K + 1 : ℕ) : ENNReal) * MeasureTheory.volume S := by
      simp [hT_vol]
    have hIcc_vol :
        MeasureTheory.volume (Set.Icc (1 / 100 : ℝ) (3 / 100)) = ENNReal.ofReal (1 / 50) := by
      rw [Real.volume_Icc]
      norm_num
    have hineq_enn : ((K + 1 : ℕ) : ENNReal) * MeasureTheory.volume S ≤ ENNReal.ofReal (1 / 50) := by
      rw [← hvol_sum, ← hvol_union, ← hIcc_vol]
      exact hvol_le
    have hineq_real : ((K + 1 : ℕ) : ℝ) * (MeasureTheory.volume S).toReal ≤ 1 / 50 := by
      have hmono := ENNReal.toReal_mono (by simp : ENNReal.ofReal (1 / 50) ≠ ⊤) hineq_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by norm_num)] at hmono
      exact hmono
    have hmul_le : ((K + 1 : ℕ) : ℝ) * η ≤ ((K + 1 : ℕ) : ℝ) * (MeasureTheory.volume S).toReal :=
      mul_le_mul_of_nonneg_left hSvol (Nat.cast_nonneg _)
    linarith
  rcases hinter with ⟨i, hi, j, hj, hij, x, hxi, hxj⟩
  have hij_ord : ∃ i' j', i' < j' ∧ j' ≤ K ∧ (T i' ∩ T j').Nonempty := by
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, by omega, ⟨x, hxi, hxj⟩⟩
    · exact ⟨j, i, hgt, by omega, ⟨x, hxj, hxi⟩⟩
  rcases hij_ord with ⟨i', j', hlt, hj'K, y, hyi, hyj⟩
  rcases hyi with ⟨u, huS, hu_eq⟩
  rcases hyj with ⟨v, hvS, hv_eq⟩
  let d : ℕ := j' - i'
  have hd_pos : 1 ≤ d := by omega
  have hd_le : d ≤ K := by omega
  have huv : u - v = (d : ℝ) * δ := by
    have hd_cast : (d : ℝ) = (j' : ℝ) - (i' : ℝ) := by
      dsimp [d]
      exact Nat.cast_sub (le_of_lt hlt)
    rw [hd_cast]
    linarith
  have hdvd : d ∣ N := Nat.dvd_factorial hd_pos hd_le
  let q : ℕ := N / d
  have hqd : q * d = N := Nat.div_mul_cancel hdvd
  let ufn : ℕ → ℝ := fun _ => u
  let vfn : ℕ → ℝ := fun idx => if idx < q then v else u
  refine ⟨ufn, vfn, ?_, ?_, ?_⟩
  · intro idx _
    dsimp [ufn, vfn]
    split_ifs
    · exact ⟨huS, hvS⟩
    · exact ⟨huS, huS⟩
  · have hsum : ∑ idx ∈ Finset.range N, (ufn idx - vfn idx) = (q : ℝ) * (u - v) := by
      have hterm : ∀ idx ∈ Finset.range N,
          ufn idx - vfn idx = if idx < q then u - v else 0 := by
        intro idx _
        dsimp [ufn, vfn]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : (Finset.range N).filter (fun idx => idx < q) = Finset.range q := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_range]
        have hqN : q ≤ N := Nat.div_le_self N d
        omega
      rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum, huv]
    dsimp [δ]
    have hqd_real : (q : ℝ) * (d : ℝ) = (N : ℝ) := by exact_mod_cast hqd
    calc
      (q : ℝ) * ((d : ℝ) * (h / (N : ℝ))) = ((q : ℝ) * (d : ℝ)) * (h / (N : ℝ)) := by ring
      _ = (N : ℝ) * (h / (N : ℝ)) := by rw [hqd_real]
      _ = h := by field_simp [hN_ne]
  · intro r hr
    have hsumr : ∑ idx ∈ Finset.range r, (ufn idx - vfn idx) = ((min r q : ℕ) : ℝ) * (u - v) := by
      have hterm : ∀ idx ∈ Finset.range r,
          ufn idx - vfn idx = if idx < q then u - v else 0 := by
        intro idx _
        dsimp [ufn, vfn]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : (Finset.range r).filter (fun idx => idx < q) = Finset.range (min r q) := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
      rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsumr, huv]
    have hnonneg : 0 ≤ ((min r q : ℕ) : ℝ) * ((d : ℝ) * δ) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hδ0)
    have hle_q : ((min r q : ℕ) : ℝ) * ((d : ℝ) * δ) ≤ (q : ℝ) * ((d : ℝ) * δ) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast min_le_right r q
      · exact mul_nonneg (Nat.cast_nonneg _) hδ0
    have hq_eq : (q : ℝ) * ((d : ℝ) * δ) = h := by
      dsimp [δ]
      have hqd_real : (q : ℝ) * (d : ℝ) = (N : ℝ) := by exact_mod_cast hqd
      calc
        (q : ℝ) * ((d : ℝ) * (h / (N : ℝ))) = ((q : ℝ) * (d : ℝ)) * (h / (N : ℝ)) := by ring
        _ = (N : ℝ) * (h / (N : ℝ)) := by rw [hqd_real]
        _ = h := by field_simp [hN_ne]
    rw [abs_of_nonneg hnonneg]
    linarith [hh.2]

lemma ix3_setIntegral_comp_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : ℝ) (hab : a ≤ b) (f : ℝ → E) :
    (∫ t in Set.Icc a b, f (t + c)) = ∫ y in Set.Icc (a + c) (b + c), f y := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le (by linarith)]
  exact intervalIntegral.integral_comp_add_right f c

lemma ix3_setIntegral_Icc_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a c b : ℝ) (hac : a ≤ c) (hcb : c ≤ b) {f : ℝ → E}
    (hf : ContinuousOn f (Set.Icc a b)) :
    (∫ t in Set.Icc a b, f t) = (∫ t in Set.Icc a c, f t) + (∫ t in Set.Icc c b, f t) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_trans hac hcb),
    ← intervalIntegral.integral_of_le hac,
    ← intervalIntegral.integral_of_le hcb]
  have hf1 : IntervalIntegrable f MeasureTheory.volume a c :=
    (hf.mono (by rw [Set.uIcc_of_le hac]; exact Set.Icc_subset_Icc_right hcb)).intervalIntegrable
  have hf2 : IntervalIntegrable f MeasureTheory.volume c b :=
    (hf.mono (by rw [Set.uIcc_of_le hcb]; exact Set.Icc_subset_Icc_left hac)).intervalIntegrable
  exact (intervalIntegral.integral_add_adjacent_intervals hf1 hf2).symm

lemma ix3_setIntegral_Icc_const (a b c : ℝ) (hab : a ≤ b) :
    (∫ _t in Set.Icc a b, c) = (b - a) * c := by
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]

lemma ix3_exists_le_avg (a b M : ℝ) (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hint : (∫ t in Set.Icc a b, f t) ≤ M) :
    ∃ t ∈ Set.Icc a b, f t ≤ M / (b - a) := by
  by_contra h
  push Not at h
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (le_of_lt hab)) hf
  have hgt : M / (b - a) < f t₀ := h t₀ ht₀_mem
  have hle : (∫ _t in Set.Icc a b, f t₀) ≤ ∫ t in Set.Icc a b, f t := by
    apply MeasureTheory.setIntegral_mono_on
    · exact MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; simp)
    · exact hf.integrableOn_Icc
    · exact measurableSet_Icc
    · intro t ht
      exact ht₀_min ht
  rw [ix3_setIntegral_Icc_const a b (f t₀) (le_of_lt hab)] at hle
  have hba_pos : 0 < b - a := by linarith
  have hmul : M < (b - a) * f t₀ := by
    have := (div_lt_iff₀ hba_pos).mp hgt
    linarith
  linarith

lemma ix3_norm_exp_I (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  have : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := by ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma ix3_exp_arg_of_norm_one (z : ℂ) (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * (Complex.arg z : ℂ)) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at h
  simp only [Complex.ofReal_one, one_mul] at h
  have hcomm : Complex.I * (Complex.arg z : ℂ) = (Complex.arg z : ℂ) * Complex.I := by ring
  rw [hcomm, h]

lemma ix3_norm_exp_sub_one_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
  have hsq : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 = 4 * (Real.sin (t / 2)) ^ 2 := by
    have hexp : Complex.exp (Complex.I * (t : ℂ)) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
      have : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := by ring
      rw [this, Complex.exp_mul_I]
      simp
    rw [hexp, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.one_im]
    have hsc := Real.sin_sq_add_cos_sq t
    have hcos : Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
      have h1 := Real.cos_two_mul' (t / 2)
      have h2 : 2 * (t / 2) = t := by ring
      rw [h2] at h1
      have hsc2 := Real.sin_sq_add_cos_sq (t / 2)
      nlinarith
    nlinarith
  have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hsq_le : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [hsq]
    have h1 : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := by
      have h2 : |Real.sin (t / 2)| ^ 2 ≤ |t / 2| ^ 2 := sq_le_sq.mpr (by simpa using hsin)
      simpa [sq_abs] using h2
    have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
    linarith
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (t : ℂ)) - 1), abs_nonneg t]

lemma ix3_abs_arg_le_two_norm_sub_one (z : ℂ) (hz : ‖z‖ = 1) (hsub : ‖z - 1‖ ≤ 1 / 2) :
    |Complex.arg z| ≤ 2 * ‖z - 1‖ := by
  have hre : 1 / 2 ≤ z.re := by
    have h1 : |(z - 1).re| ≤ ‖z - 1‖ := Complex.abs_re_le_norm (z - 1)
    simp only [Complex.sub_re, Complex.one_re] at h1
    linarith [(abs_le.mp h1).1]
  have harg_lt : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
  have hsin_eq : Real.sin (Complex.arg z) = z.im := by
    have h := Complex.sin_arg z
    rw [hz, div_one] at h
    exact h
  have habs_sin : |Real.sin (Complex.arg z)| ≤ ‖z - 1‖ := by
    rw [hsin_eq]
    have h1 : |(z - 1).im| ≤ ‖z - 1‖ := Complex.abs_im_le_norm (z - 1)
    simpa [Complex.sub_im, Complex.one_im] using h1
  have hsin_ge : |Complex.arg z| / 2 ≤ |Real.sin (Complex.arg z)| := by
    have h1 : 2 / Real.pi * |Complex.arg z| ≤ Real.sin |Complex.arg z| :=
      Real.mul_le_sin (abs_nonneg _) (le_of_lt harg_lt)
    have hsin_abs : Real.sin |Complex.arg z| = |Real.sin (Complex.arg z)| := by
      have harg_b := abs_lt.mp harg_lt
      rcases le_or_gt 0 (Complex.arg z) with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))]
      · rw [abs_of_neg h0, Real.sin_neg, abs_of_nonpos]
        have hpos : 0 ≤ Real.sin (-Complex.arg z) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        rw [Real.sin_neg] at hpos
        linarith
    rw [hsin_abs] at h1
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith
    have hmul := mul_le_mul_of_nonneg_right h2pi (abs_nonneg (Complex.arg z))
    linarith
  linarith

lemma ix3_abs_arg_le_of_near_one (z : ℂ) (hsub : ‖z - 1‖ ≤ 1 / 4) :
    |Complex.arg z| ≤ 4 * ‖z - 1‖ := by
  have hz_ge : 3 / 4 ≤ ‖z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  let w : ℂ := z / (‖z‖ : ℂ)
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hz_pos), div_self (ne_of_gt hz_pos)]
  have hw_arg : Complex.arg w = Complex.arg z := by
    dsimp [w]
    rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv, Complex.arg_real_mul z (inv_pos.mpr hz_pos)]
  have hw_sub : ‖w - 1‖ ≤ 2 * ‖z - 1‖ := by
    have h1 : w - z = (1 - ‖z‖ : ℝ) • w := by
      rw [Complex.real_smul]
      dsimp [w]
      have hz_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hz_pos)
      field_simp [hz_ne]
      push_cast
      ring
    have h2 : ‖w - z‖ = |1 - ‖z‖| := by
      rw [h1, norm_smul, Real.norm_eq_abs, hw_norm, mul_one]
    have h3 : |1 - ‖z‖| ≤ ‖z - 1‖ := by
      rw [abs_le]
      have ha := norm_sub_norm_le (1 : ℂ) z
      have hb := norm_sub_norm_le z (1 : ℂ)
      rw [norm_one, norm_sub_rev] at ha
      rw [norm_one] at hb
      constructor <;> linarith
    have htri : ‖w - 1‖ ≤ ‖w - z‖ + ‖z - 1‖ := by
      have : w - 1 = (w - z) + (z - 1) := by ring
      rw [this]
      exact norm_add_le _ _
    linarith
  rw [← hw_arg]
  have h := ix3_abs_arg_le_two_norm_sub_one w hw_norm (by linarith)
  linarith

lemma ix3_arg_add_approx (a b c : ℂ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε_small : ε ≤ 1 / 100)
    (ha : ‖a - 1‖ ≤ 1 / 4) (hb : ‖b - 1‖ ≤ 1 / 4) (hc : ‖c - 1‖ ≤ 1 / 4)
    (ha_lo : 1 - ε ≤ ‖a‖) (ha_hi : ‖a‖ ≤ 1)
    (hb_lo : 1 - ε ≤ ‖b‖) (hb_hi : ‖b‖ ≤ 1)
    (hc_lo : 1 - ε ≤ ‖c‖) (hc_hi : ‖c‖ ≤ 1)
    (hmul : ‖c - a * b‖ ≤ 4 * ε) :
    |Complex.arg c - Complex.arg a - Complex.arg b| ≤ 14 * ε := by
  have ha_pos : 0 < ‖a‖ := by linarith
  have hb_pos : 0 < ‖b‖ := by linarith
  have hc_pos : 0 < ‖c‖ := by linarith
  let u : ℂ := a / (‖a‖ : ℂ)
  let v : ℂ := b / (‖b‖ : ℂ)
  let w : ℂ := c / (‖c‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ha_pos), div_self (ne_of_gt ha_pos)]
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hb_pos), div_self (ne_of_gt hb_pos)]
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc_pos), div_self (ne_of_gt hc_pos)]
  have hu_arg : Complex.arg u = Complex.arg a := by
    dsimp [u]; rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv, Complex.arg_real_mul a (inv_pos.mpr ha_pos)]
  have hv_arg : Complex.arg v = Complex.arg b := by
    dsimp [v]; rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv, Complex.arg_real_mul b (inv_pos.mpr hb_pos)]
  have hw_arg : Complex.arg w = Complex.arg c := by
    dsimp [w]; rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv, Complex.arg_real_mul c (inv_pos.mpr hc_pos)]
  have hnorm_diff : ∀ z : ℂ, 1 - ε ≤ ‖z‖ → ‖z‖ ≤ 1 → ‖z / (‖z‖ : ℂ) - z‖ ≤ ε := by
    intro z hz1 hz2
    have hz_pos : 0 < ‖z‖ := by linarith
    have hz_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hz_pos)
    have h1 : z / (‖z‖ : ℂ) - z = (1 - ‖z‖ : ℝ) • (z / (‖z‖ : ℂ)) := by
      rw [Complex.real_smul]; field_simp [hz_ne]; push_cast; ring
    have h2 : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hz_pos), div_self (ne_of_gt hz_pos)]
    rw [h1, norm_smul, Real.norm_eq_abs, h2, mul_one, abs_of_nonneg (by linarith)]
    linarith
  have hua : ‖u - a‖ ≤ ε := hnorm_diff a ha_lo ha_hi
  have hvb : ‖v - b‖ ≤ ε := hnorm_diff b hb_lo hb_hi
  have hwc : ‖w - c‖ ≤ ε := hnorm_diff c hc_lo hc_hi
  have hw_uv : ‖w - u * v‖ ≤ 7 * ε := by
    have hdecomp : w - u * v = (w - c) + (c - a * b) + (a - u) * b + u * (b - v) := by ring
    rw [hdecomp]
    have h1 := norm_add_le ((w - c) + (c - a * b) + (a - u) * b) (u * (b - v))
    have h2 := norm_add_le ((w - c) + (c - a * b)) ((a - u) * b)
    have h3 := norm_add_le (w - c) (c - a * b)
    rw [norm_mul, hu_norm, one_mul, norm_sub_rev b v] at h1
    rw [norm_mul, norm_sub_rev a u] at h2
    have hab_b : ‖u - a‖ * ‖b‖ ≤ ε := by nlinarith [norm_nonneg (u - a)]
    linarith
  set θ : ℝ := Complex.arg c - Complex.arg a - Complex.arg b
  have hθ_exp : Complex.exp (Complex.I * (θ : ℂ)) = w * (u * v)⁻¹ := by
    have h1 : Complex.exp (Complex.I * (Complex.arg w : ℂ)) = w := ix3_exp_arg_of_norm_one w hw_norm
    have h2 : Complex.exp (Complex.I * (Complex.arg u : ℂ)) = u := ix3_exp_arg_of_norm_one u hu_norm
    have h3 : Complex.exp (Complex.I * (Complex.arg v : ℂ)) = v := ix3_exp_arg_of_norm_one v hv_norm
    dsimp [θ]
    rw [← hu_arg, ← hv_arg, ← hw_arg]
    have hexp_eq : Complex.exp (Complex.I * ((Complex.arg w - Complex.arg u - Complex.arg v : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (Complex.arg w : ℂ)) *
          (Complex.exp (Complex.I * (Complex.arg u : ℂ)) * Complex.exp (Complex.I * (Complex.arg v : ℂ)))⁻¹ := by
      rw [← Complex.exp_add, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp_eq, h1, h2, h3]
  have hθ_bound : |θ| < Real.pi := by
    have ha_arg := ix3_abs_arg_le_of_near_one a ha
    have hb_arg := ix3_abs_arg_le_of_near_one b hb
    have hc_arg := ix3_abs_arg_le_of_near_one c hc
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    rw [abs_lt]
    have ha' := abs_le.mp ha_arg
    have hb' := abs_le.mp hb_arg
    have hc' := abs_le.mp hc_arg
    constructor <;> linarith
  have harg_eq : Complex.arg (w * (u * v)⁻¹) = θ := by
    rw [← hθ_exp]
    have hcomm : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
    rw [hcomm, Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨(abs_lt.mp hθ_bound).1, le_of_lt (abs_lt.mp hθ_bound).2⟩
  have hq_norm : ‖w * (u * v)⁻¹‖ = 1 := by
    rw [norm_mul, norm_inv, norm_mul, hw_norm, hu_norm, hv_norm]
    norm_num
  have hq_sub : ‖w * (u * v)⁻¹ - 1‖ = ‖w - u * v‖ := by
    have huv_ne : u * v ≠ 0 := by
      intro h0
      have := congrArg norm h0
      rw [norm_mul, hu_norm, hv_norm, norm_zero] at this
      norm_num at this
    have h1 : w * (u * v)⁻¹ - 1 = (w - u * v) * (u * v)⁻¹ := by
      rw [sub_mul, mul_inv_cancel₀ huv_ne]
    rw [h1, norm_mul, norm_inv, norm_mul, hu_norm, hv_norm]
    norm_num
  rw [← harg_eq]
  have h := ix3_abs_arg_le_two_norm_sub_one (w * (u * v)⁻¹) hq_norm (by rw [hq_sub]; linarith)
  rw [hq_sub] at h
  linarith

lemma ix3_abs_arg_ge_of_norm_sub_one (z : ℂ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hz_lo : 1 - ε ≤ ‖z‖) (hz_hi : ‖z‖ ≤ 1) :
    ‖z - 1‖ - ε ≤ |Complex.arg z| := by
  have hz_pos : 0 < ‖z‖ := by linarith
  let w : ℂ := z / (‖z‖ : ℂ)
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hz_pos), div_self (ne_of_gt hz_pos)]
  have hw_arg : Complex.arg w = Complex.arg z := by
    dsimp [w]
    rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv, Complex.arg_real_mul z (inv_pos.mpr hz_pos)]
  have hwz : ‖w - z‖ ≤ ε := by
    have hz_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hz_pos)
    have h1 : w - z = (1 - ‖z‖ : ℝ) • w := by
      rw [Complex.real_smul]; dsimp [w]; field_simp [hz_ne]; push_cast; ring
    rw [h1, norm_smul, Real.norm_eq_abs, hw_norm, mul_one, abs_of_nonneg (by linarith)]
    linarith
  have htri : ‖z - 1‖ ≤ ‖z - w‖ + ‖w - 1‖ := by
    have : z - 1 = (z - w) + (w - 1) := by ring
    rw [this]
    exact norm_add_le _ _
  rw [norm_sub_rev z w] at htri
  have hw1 : ‖w - 1‖ ≤ |Complex.arg w| := by
    conv_lhs => rw [← ix3_exp_arg_of_norm_one w hw_norm]
    exact ix3_norm_exp_sub_one_le (Complex.arg w)
  rw [hw_arg] at hw1
  linarith

lemma ix3_abs_arg_le_four_thirds (z : ℂ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100)
    (hsub : ‖z - 1‖ ≤ 1 / 4) (hz_lo : 1 - ε ≤ ‖z‖) (hz_hi : ‖z‖ ≤ 1) :
    |Complex.arg z| ≤ (4 / 3 : ℝ) * (‖z - 1‖ + ε) := by
  have hz_pos : 0 < ‖z‖ := by linarith
  let w : ℂ := z / (‖z‖ : ℂ)
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hz_pos), div_self (ne_of_gt hz_pos)]
  have hw_arg : Complex.arg w = Complex.arg z := by
    dsimp [w]
    rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv, Complex.arg_real_mul z (inv_pos.mpr hz_pos)]
  have hwz : ‖w - z‖ ≤ ε := by
    have hz_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hz_pos)
    have h1 : w - z = (1 - ‖z‖ : ℝ) • w := by
      rw [Complex.real_smul]; dsimp [w]; field_simp [hz_ne]; push_cast; ring
    rw [h1, norm_smul, Real.norm_eq_abs, hw_norm, mul_one, abs_of_nonneg (by linarith)]
    linarith
  have hw1 : ‖w - 1‖ ≤ ‖z - 1‖ + ε := by
    have : w - 1 = (w - z) + (z - 1) := by ring
    rw [this]
    linarith [norm_add_le (w - z) (z - 1)]
  set θ := Complex.arg w
  have hθ_le : |θ| ≤ 2 * ‖w - 1‖ := ix3_abs_arg_le_two_norm_sub_one w hw_norm (by linarith)
  have hθ_small : |θ| ≤ 3 / 5 := by linarith
  have hsin_eq : ‖w - 1‖ = 2 * |Real.sin (θ / 2)| := by
    have hexp : w = Complex.exp (Complex.I * (θ : ℂ)) := (ix3_exp_arg_of_norm_one w hw_norm).symm
    have hsq : ‖w - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
      rw [hexp]
      have h1 : Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
        have : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
        rw [this, Complex.exp_mul_I]
        simp
      rw [h1, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im,
        Complex.mul_im, Complex.one_im]
      have hsc := Real.sin_sq_add_cos_sq θ
      have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
        have hc := Real.cos_two_mul' (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at hc
        have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
        nlinarith
      rw [mul_pow, sq_abs]
      nlinarith
    nlinarith [norm_nonneg (w - 1), abs_nonneg (Real.sin (θ / 2))]
  have hsin_lb : (3 / 4 : ℝ) * |θ / 2| ≤ |Real.sin (θ / 2)| := by
    have hu_nn : 0 ≤ |θ / 2| := abs_nonneg _
    have hu_le : |θ / 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hsin_abs : |Real.sin (θ / 2)| = Real.sin |θ / 2| := by
      have hu_b := abs_le.mp hu_le
      rcases le_or_gt 0 (θ / 2) with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_gt_three]))]
      · rw [abs_of_neg h0, Real.sin_neg, abs_of_nonpos]
        have hpos : 0 ≤ Real.sin (-(θ / 2)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
        rw [Real.sin_neg] at hpos
        linarith
    rw [hsin_abs]
    by_cases h0 : |θ / 2| = 0
    · simp [h0]
    · have hpos : 0 < |θ / 2| := lt_of_le_of_ne hu_nn (Ne.symm h0)
      have hcub' := Real.sin_gt_sub_cube hpos
      have hsq : |θ / 2| ^ 2 ≤ 1 := by nlinarith
      have hcu : |θ / 2| ^ 3 ≤ |θ / 2| := by
        have : |θ / 2| ^ 3 = |θ / 2| ^ 2 * |θ / 2| := by ring
        nlinarith
      linarith
  rw [← hw_arg]
  have habs_div : |θ / 2| = |θ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs_div] at hsin_lb
  linarith

lemma ix3_sq_sum_le (N : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range N, f j) ^ 2 ≤ (N : ℝ) * ∑ j ∈ Finset.range N, (f j) ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
    set S := ∑ j ∈ Finset.range n, f j
    set Q := ∑ j ∈ Finset.range n, (f j) ^ 2
    by_cases hn : n = 0
    · subst hn; simp [S, Q]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hkey : (n : ℝ) * (((n : ℝ) + 1) * (Q + (f n) ^ 2) - (S + f n) ^ 2) =
          ((n : ℝ) + 1) * ((n : ℝ) * Q - S ^ 2) + (S - (n : ℝ) * f n) ^ 2 := by ring
      have hnn : 0 ≤ (n : ℝ) * (((n : ℝ) + 1) * (Q + (f n) ^ 2) - (S + f n) ^ 2) := by
        rw [hkey]
        nlinarith [sq_nonneg (S - (n : ℝ) * f n)]
      nlinarith

lemma ix3_sq_le_two_sq_add {x y z : ℝ} (hx : 0 ≤ x) (hle : x ≤ y + z) :
    x ^ 2 ≤ 2 * y ^ 2 + 2 * z ^ 2 := by
  nlinarith [sq_nonneg (y - z)]

lemma ix3_integrableOn_finset_sum {ι : Type*} (s : Finset ι) {t : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) t) :
    MeasureTheory.IntegrableOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MeasureTheory.integrableOn_zero
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma ix3_setIntegral_finset_sum {ι : Type*} (s : Finset ι) {t : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) t) :
    (∫ x in t, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in t, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (ix3_integrableOn_finset_sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

lemma ix3_continuousOn_finset_sum {ι : Type*} (s : Finset ι) {t : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousOn_const
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma ix3_setIntegral_mono_add {s : Set ℝ} (hs : MeasurableSet s) {f g h : ℝ → ℝ}
    (hf : MeasureTheory.IntegrableOn f s) (hg : MeasureTheory.IntegrableOn g s)
    (hh : MeasureTheory.IntegrableOn h s) (hle : ∀ x ∈ s, f x ≤ g x + h x) :
    (∫ x in s, f x) ≤ (∫ x in s, g x) + (∫ x in s, h x) := by
  have h1 := MeasureTheory.setIntegral_mono_on hf (hg.add hh) hs hle
  have h2 : (∫ x in s, (g + h) x) = (∫ x in s, g x) + (∫ x in s, h x) :=
    MeasureTheory.integral_add hg hh
  exact h1.trans_eq h2


