import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.MellinStep0
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.LargeXKl

/-!
Large X half, one dyadic box: for coefficients supported in `[P, 2P)` and `[Q, 2Q)`, only the
moduli `L ≤ c ≤ 8L` with `L = 2 pi sqrt(PQ)/X` contribute; Mellin inversion on the line
`Re w = 0` separates the variables, and the complex-weighted large sieve bounds each slice.
-/

open MeasureTheory Finset

namespace DISoft

lemma phi_line_bound : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (X : ℝ) (φ : ℝ → ℝ), 0 < X → ContDiff ℝ 4 φ →
    Function.support φ ⊆ Set.Icc (X / 2) (2 * X) →
    (∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ))) →
    ∀ t : ℝ, ‖Phi X φ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C0 * (1 + t ^ 2)⁻¹ := by
  obtain ⟨C, hC⟩ := Phi_decay 1
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro X φ hX hφ hsupp hder t
  have hre : |(((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I).re| ≤ 1 := by simp
  have h := hC X φ hX hφ hsupp hder _ hre
  have hnorm : ‖((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ = |t| := by simp
  rw [hnorm] at h
  have ha := abs_nonneg t
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hle : 1 + t ^ 2 ≤ (1 + |t|) ^ 4 := by
    have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    rw [this]
    nlinarith [pow_nonneg ha 2, pow_nonneg ha 3, pow_nonneg ha 4]
  calc _ ≤ C / (1 + |t|) ^ 4 := h
    _ ≤ max C 0 / (1 + |t|) ^ 4 := by gcongr; exact le_max_left _ _
    _ ≤ max C 0 / (1 + t ^ 2) := div_le_div_of_nonneg_left (le_max_right _ _) hpos hle
    _ = _ := by rw [div_eq_mul_inv]

lemma phi_line_cont (X : ℝ) (φ : ℝ → ℝ) (hX : 0 < X) (hφ : ContDiff ℝ 4 φ)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X)) :
    Continuous (fun t : ℝ => Phi X φ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
  (Phi_differentiable X φ hX hφ hsupp).continuous.comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))

lemma int_aux (F : ℝ → ℂ) (hF : Integrable F) (k : ℂ) (u : ℝ) (hu : 0 < u) (c : ℕ)
    (hc : 1 ≤ c) :
    Integrable (fun t : ℝ => k * (F t * (u : ℂ) ^ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      (c : ℂ) ^ (-(((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) := by
  have hs : Continuous (fun t : ℝ => ((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have hg : Continuous (fun t : ℝ => (u : ℂ) ^ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      (c : ℂ) ^ (-(((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) :=
    (hs.const_cpow (Or.inl hu0)).mul (hs.neg.const_cpow (Or.inl hc0))
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hbd : ∀ t : ℝ, ‖(u : ℂ) ^ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      (c : ℂ) ^ (-(((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 1 := by
    intro t
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, ← Complex.ofReal_natCast c,
      Complex.norm_cpow_eq_rpow_re_of_pos hcpos]
    simp
  have h1 := hF.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hbd)
  refine (h1.const_mul k).congr (ae_of_all _ (fun t => ?_))
  simp only
  ring

lemma cpow_split (m n : ℕ) (X : ℝ) (hX : 0 < X) (s : ℂ) :
    ((4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / X : ℝ) : ℂ) ^ s =
      ((4 * Real.pi / X : ℝ) : ℂ) ^ s * ((Real.sqrt m : ℝ) : ℂ) ^ s *
        ((Real.sqrt n : ℝ) : ℂ) ^ s := by
  have h : 4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / X =
      (4 * Real.pi / X * Real.sqrt m) * Real.sqrt n := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]
    ring
  have h1 : (0 : ℝ) ≤ 4 * Real.pi / X := div_nonneg (by positivity) hX.le
  rw [h, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (mul_nonneg h1 (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _), Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg h1 (Real.sqrt_nonneg _)]

lemma norm_line_cpow (x : ℝ) (hx : 0 < x) (t : ℝ) :
    ‖(x : ℂ) ^ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma norm_line_cpow_neg (c : ℕ) (hc : 1 ≤ c) (t : ℝ) :
    ‖(c : ℂ) ^ (-(((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ = 1 := by
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  rw [← Complex.ofReal_natCast c, Complex.norm_cpow_eq_rpow_re_of_pos hcpos]
  simp

lemma twist_norm (a : ℕ → ℂ) (M : ℕ) (t : ℝ) :
    ∑ m ∈ Finset.Icc 1 M, ‖a m * ((Real.sqrt m : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
      ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 := by
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [Finset.mem_Icc] at hm
  have hpos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm.1)
  rw [norm_mul, norm_line_cpow _ hpos, mul_one]

/-- One dyadic box. -/
theorem box_bound (hLS : LargeSieveStmt) : ∃ K0 : ℝ, 0 ≤ K0 ∧
    ∀ (X : ℝ) (φ : ℝ → ℝ) (D P Q : ℕ) (a b : ℕ → ℂ) (L : ℝ),
    L = 2 * Real.pi * Real.sqrt ((P * Q : ℕ) : ℝ) / X → 0 < X → ContDiff ℝ 4 φ →
    Function.support φ ⊆ Set.Icc (X / 2) (2 * X) →
    (∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ))) →
    1 ≤ P → 1 ≤ Q → (∀ m, a m ≠ 0 → P ≤ m) → (∀ n, b n ≠ 0 → Q ≤ n) →
    ‖Kf X φ D (2 * P) (2 * Q) a b‖ ≤
      K0 * (1 / max 1 L * Real.sqrt (((Nat.floor (8 * L) : ℕ) : ℝ) ^ 2 + ((2 * P : ℕ) : ℝ)) *
        Real.sqrt (((Nat.floor (8 * L) : ℕ) : ℝ) ^ 2 + ((2 * Q : ℕ) : ℝ))) *
        Real.sqrt (∑ m ∈ Finset.Icc 1 (2 * P), ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 (2 * Q), ‖b n‖ ^ 2) := by
  obtain ⟨C0, hC0, hΦb0⟩ := phi_line_bound
  set κ : ℝ := ‖(1 / (2 * (Real.pi : ℂ)))‖ with hκ
  refine ⟨κ * (C0 * Real.pi), by positivity, ?_⟩
  intro X φ D P Q a b L hL hX hφ hsupp hder hP hQ ha hb
  have hΦb := hΦb0 X φ hX hφ hsupp hder
  have hΦc := phi_line_cont X φ hX hφ hsupp
  have hΦi : Integrable (fun t : ℝ => Phi X φ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
    (integrable_inv_one_add_sq.const_mul C0).mono' hΦc.aestronglyMeasurable (ae_of_all _ hΦb)
  have hΦint : ∫ t : ℝ, ‖Phi X φ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C0 * Real.pi := by
    calc _ ≤ ∫ t : ℝ, C0 * (1 + t ^ 2)⁻¹ :=
          integral_mono hΦi.norm (integrable_inv_one_add_sq.const_mul C0) (fun t => hΦb t)
      _ = C0 * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  -- geometry of the box
  have hPQ : (0 : ℝ) < ((P * Q : ℕ) : ℝ) := by
    have : 1 ≤ P * Q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    exact_mod_cast this
  set r0 : ℝ := Real.sqrt ((P * Q : ℕ) : ℝ) with hr0
  have hr0pos : 0 < r0 := Real.sqrt_pos.mpr hPQ
  have hLpos : 0 < L := by rw [hL]; positivity
  have hLX : L * X = 2 * Real.pi * r0 := by rw [hL]; field_simp
  set C2 : ℕ := Nat.floor (8 * L) with hC2
  set W : ℝ := 1 / max 1 L with hW
  have hW0 : 0 ≤ W := div_nonneg zero_le_one (le_trans zero_le_one (le_max_left _ _))
  set T : ℕ → ℂ := fun c => ∑ m ∈ Finset.Icc 1 (2 * P), ∑ n ∈ Finset.Icc 1 (2 * Q),
    a m * b n * klS m n c * (φ (4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / (c : ℝ)) : ℂ)
    with hT
  have hvan : ∀ c : ℕ, 1 ≤ c → ((c : ℝ) < L ∨ 8 * L < c) → T c = 0 := by
    intro c hc hcL
    refine Finset.sum_eq_zero (fun m hm => Finset.sum_eq_zero (fun n hn => ?_))
    by_cases ham : a m = 0
    · simp [ham]
    by_cases hbn : b n = 0
    · simp [hbn]
    have hPm := ha m ham
    have hQn := hb n hbn
    rw [Finset.mem_Icc] at hm hn
    have hφ0 : φ (4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / (c : ℝ)) = 0 := by
      by_contra hne
      have hmem := hsupp (Function.mem_support.mpr hne)
      rw [Set.mem_Icc] at hmem
      have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
      have h1 := (le_div_iff₀ hc0).mp hmem.1
      have h2 := (div_le_iff₀ hc0).mp hmem.2
      have hr1 : r0 ≤ Real.sqrt ((m * n : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul hPm hQn)
      have hr2 : Real.sqrt ((m * n : ℕ) : ℝ) ≤ 2 * r0 := by
        have h4 : ((m * n : ℕ) : ℝ) ≤ 4 * ((P * Q : ℕ) : ℝ) := by
          have := Nat.mul_le_mul hm.2 hn.2
          have h' : ((m * n : ℕ) : ℝ) ≤ ((2 * P * (2 * Q) : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith
        calc _ ≤ Real.sqrt (4 * ((P * Q : ℕ) : ℝ)) := Real.sqrt_le_sqrt h4
          _ = 2 * r0 := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
      have hpi := Real.pi_pos
      rcases hcL with h | h
      · have e1 := mul_lt_mul_of_pos_left h (by positivity : (0 : ℝ) < 2 * X)
        have e2 := mul_le_mul_of_nonneg_left hr1 hpi.le
        nlinarith
      · have e1 := mul_lt_mul_of_pos_left h (by positivity : (0 : ℝ) < X / 2)
        have e2 := mul_le_mul_of_nonneg_left hr2 hpi.le
        nlinarith
    rw [hφ0]
    simp
  set g : ℕ → ℂ := fun c => if c ≤ D ∧ L ≤ (c : ℝ) then (1 : ℂ) / (c : ℂ) else 0 with hg
  -- Step A: restrict the moduli
  have hA : Kf X φ D (2 * P) (2 * Q) a b = ∑ c ∈ Finset.Icc 1 C2, g c * T c := by
    unfold Kf
    show ∑ c ∈ Finset.Icc 1 D, (1 : ℂ) / (c : ℂ) * T c = _
    calc ∑ c ∈ Finset.Icc 1 D, (1 : ℂ) / (c : ℂ) * T c
        = ∑ c ∈ Finset.Icc 1 D, g c * T c := by
          refine Finset.sum_congr rfl (fun c hc => ?_)
          rw [Finset.mem_Icc] at hc
          by_cases hLc : L ≤ (c : ℝ)
          · have : g c = 1 / (c : ℂ) := by rw [hg]; exact ite_eq_left_iff.mpr (fun h' => absurd ⟨hc.2, hLc⟩ h')
            rw [this]
          · rw [hvan c hc.1 (Or.inl (not_le.mp hLc))]
            simp
      _ = ∑ c ∈ Finset.Icc 1 (D + C2), g c * T c := by
          refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) ?_
          intro c hc hnot
          have hcD : ¬ (c ≤ D ∧ L ≤ (c : ℝ)) := fun h =>
            hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hc).1, h.1⟩)
          have : g c = 0 := by rw [hg]; exact ite_eq_right_iff.mpr (fun h' => absurd h' hcD)
          rw [this, zero_mul]
      _ = ∑ c ∈ Finset.Icc 1 C2, g c * T c := by
          symm
          refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) ?_
          intro c hc hnot
          rw [Finset.mem_Icc] at hc
          have hcC : C2 < c := by
            by_contra h
            exact hnot (Finset.mem_Icc.mpr ⟨hc.1, by omega⟩)
          have h8 : 8 * L < c := by
            have := Nat.lt_floor_add_one (8 * L)
            have h' : ((C2 : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast hcC
            rw [hC2] at h'
            linarith
          rw [hvan c hc.1 (Or.inr h8), mul_zero]
  -- Step B: Mellin inversion
  set H : ℕ → ℕ → ℕ → ℝ → ℂ := fun c m n t =>
    (g c * a m * b n * klS m n c * (1 / (2 * (Real.pi : ℂ)))) *
      (Phi X φ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        ((4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / X : ℝ) : ℂ) ^
          (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        (c : ℂ) ^ (-(((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) with hH
  have hB : ∀ c ∈ Finset.Icc 1 C2, g c * T c =
      ∑ m ∈ Finset.Icc 1 (2 * P), ∑ n ∈ Finset.Icc 1 (2 * Q), ∫ t : ℝ, H c m n t := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    simp only [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun n hn => ?_))
    rw [Finset.mem_Icc] at hm hn
    rw [Phi_inversion_kloosterman X φ hX hφ hsupp hder 0 m n c hm.1 hn.1 hc.1]
    simp only [hH]
    rw [integral_const_mul]
    ring
  have hHi : ∀ c ∈ Finset.Icc 1 C2, ∀ m ∈ Finset.Icc 1 (2 * P), ∀ n ∈ Finset.Icc 1 (2 * Q),
      Integrable (H c m n) := by
    intro c hc m hm n hn
    rw [Finset.mem_Icc] at hc hm hn
    have hmn : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by
      have : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      exact_mod_cast this
    have hu : 0 < 4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / X := by
      have := Real.sqrt_pos.mpr hmn
      positivity
    simp only [hH]
    exact int_aux _ hΦi _ _ hu c hc.1
  have hint_eq : ∑ c ∈ Finset.Icc 1 C2, ∑ m ∈ Finset.Icc 1 (2 * P),
      ∑ n ∈ Finset.Icc 1 (2 * Q), ∫ t : ℝ, H c m n t =
      ∫ t : ℝ, ∑ c ∈ Finset.Icc 1 C2, ∑ m ∈ Finset.Icc 1 (2 * P),
        ∑ n ∈ Finset.Icc 1 (2 * Q), H c m n t := by
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl (fun c hc => ?_)
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl (fun m hm => ?_)
        rw [integral_finsetSum]
        intro n hn
        exact hHi c hc m hm n hn
      · intro m hm
        exact integrable_finsetSum _ (fun n hn => hHi c hc m hm n hn)
    · intro c hc
      exact integrable_finsetSum _ (fun m hm => integrable_finsetSum _
        (fun n hn => hHi c hc m hm n hn))
  -- Step C: pointwise factorization
  have hpt : ∀ t : ℝ, ∑ c ∈ Finset.Icc 1 C2, ∑ m ∈ Finset.Icc 1 (2 * P),
      ∑ n ∈ Finset.Icc 1 (2 * Q), H c m n t =
      ((1 / (2 * (Real.pi : ℂ))) * Phi X φ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        ((4 * Real.pi / X : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
      ∑ c ∈ Finset.Icc 1 C2, (g c * (c : ℂ) ^ (-(((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
        ∑ m ∈ Finset.Icc 1 (2 * P), ∑ n ∈ Finset.Icc 1 (2 * Q),
          (a m * ((Real.sqrt m : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
          (b n * ((Real.sqrt n : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
          klS m n c := by
    intro t
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun m _ =>
      Finset.sum_congr rfl (fun n _ => ?_)))
    simp only [hH]
    rw [cpow_split m n X hX]
    ring
  -- Step D: weights
  have hw : ∀ t : ℝ, ∀ c ∈ Finset.Icc 1 C2,
      ‖g c * (c : ℂ) ^ (-(((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ W := by
    intro t c hc
    rw [Finset.mem_Icc] at hc
    rw [norm_mul, norm_line_cpow_neg c hc.1 t, mul_one]
    by_cases h : c ≤ D ∧ L ≤ (c : ℝ)
    · have : g c = 1 / (c : ℂ) := by rw [hg]; exact ite_eq_left_iff.mpr (fun h' => absurd h h')
      rw [this, norm_div, norm_one, Complex.norm_natCast, hW]
      exact one_div_le_one_div_of_le (lt_of_lt_of_le one_pos (le_max_left _ _))
        (max_le (by exact_mod_cast hc.1) h.2)
    · have : g c = 0 := by rw [hg]; exact ite_eq_right_iff.mpr (fun h' => absurd h' h)
      rw [this, norm_zero]
      exact hW0
  set Bnd : ℝ := W * Real.sqrt ((C2 : ℝ) ^ 2 + ((2 * P : ℕ) : ℝ)) *
    Real.sqrt ((C2 : ℝ) ^ 2 + ((2 * Q : ℕ) : ℝ)) *
    Real.sqrt (∑ m ∈ Finset.Icc 1 (2 * P), ‖a m‖ ^ 2) *
    Real.sqrt (∑ n ∈ Finset.Icc 1 (2 * Q), ‖b n‖ ^ 2) with hBnd
  have hBnd0 : 0 ≤ Bnd := by positivity
  have he1 : ∀ t : ℝ, ‖((4 * Real.pi / X : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ = 1 :=
    fun t => norm_line_cpow _ (by positivity) t
  have hbound : ∀ t : ℝ, ‖∑ c ∈ Finset.Icc 1 C2, ∑ m ∈ Finset.Icc 1 (2 * P),
      ∑ n ∈ Finset.Icc 1 (2 * Q), H c m n t‖ ≤
      (κ * Bnd) * ‖Phi X φ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
    intro t
    rw [hpt t, norm_mul, norm_mul, norm_mul, he1 t, ← hκ]
    have hkl := kl_weighted_complex hLS
      (fun m => a m * ((Real.sqrt m : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      (fun n => b n * ((Real.sqrt n : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      (2 * P) (2 * Q) C2 (by omega) (by omega)
      (fun c => g c * (c : ℂ) ^ (-(((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) W hW0 (hw t)
    rw [twist_norm a (2 * P) t, twist_norm b (2 * Q) t] at hkl
    have hκ0 : 0 ≤ κ := norm_nonneg _
    calc κ * ‖Phi X φ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ * 1 * _ ≤
        κ * ‖Phi X φ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ * 1 * Bnd := by
          gcongr
      _ = _ := by ring
  rw [hA, Finset.sum_congr rfl hB, hint_eq]
  calc _ ≤ ∫ t : ℝ, (κ * Bnd) * ‖Phi X φ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
        norm_integral_le_of_norm_le (hΦi.norm.const_mul _) (ae_of_all _ hbound)
    _ = (κ * Bnd) * ∫ t : ℝ, ‖Phi X φ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
        integral_const_mul _ _
    _ ≤ (κ * Bnd) * (C0 * Real.pi) :=
        mul_le_mul_of_nonneg_left hΦint (mul_nonneg (norm_nonneg _) hBnd0)
    _ = _ := by rw [hBnd, hW]; ring

end DISoft
