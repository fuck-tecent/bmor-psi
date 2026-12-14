import Mathlib

namespace MajorResidueSubdivisionAux

open scoped BigOperators
open MeasureTheory intervalIntegral

private noncomputable def phaseAux (t : ℝ) (k : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * t * (k : ℝ)) : ℂ) * Complex.I)

private lemma norm_phaseAux (t : ℝ) (k : ℕ) : ‖phaseAux t k‖ = 1 := by
  unfold phaseAux
  simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using
    Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t * (k : ℝ))

private lemma phaseAux_add (t₁ t₂ : ℝ) (k : ℕ) :
    phaseAux (t₁ + t₂) k = phaseAux t₁ k * phaseAux t₂ k := by
  unfold phaseAux
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma phaseAux_sub (t₁ t₂ : ℝ) (k : ℕ) :
    phaseAux t₁ k = phaseAux t₂ k * phaseAux (t₁ - t₂) k := by
  have h := phaseAux_add t₂ (t₁ - t₂) k
  rw [add_sub_cancel] at h
  exact h

private lemma norm_phaseAux_sub_le (β : ℝ) {n₀ n : ℕ} (hn : n₀ ≤ n) :
    ‖phaseAux β n - phaseAux β n₀‖ ≤ 2 * Real.pi * |β| * ((n - n₀ : ℕ) : ℝ) := by
  let θ : ℝ := 2 * Real.pi * β * ((n - n₀ : ℕ) : ℝ)
  have hdiff : phaseAux β n = phaseAux β n₀ * Complex.exp (Complex.I * (θ : ℂ)) := by
    unfold phaseAux θ
    rw [← Complex.exp_add]
    congr 1
    have hn' : (n : ℝ) = (n₀ : ℝ) + ((n - n₀ : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_sub_of_le hn).symm
    rw [hn']
    push_cast
    ring
  have hdiff_sub : phaseAux β n - phaseAux β n₀ =
      phaseAux β n₀ * (Complex.exp (Complex.I * (θ : ℂ)) - 1) := by
    rw [hdiff]
    ring
  rw [hdiff_sub, norm_mul, norm_phaseAux, one_mul]
  calc
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ ‖θ‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |2 * Real.pi * β * ((n - n₀ : ℕ) : ℝ)| := rfl
    _ = 2 * Real.pi * |β| * ((n - n₀ : ℕ) : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        abs_of_nonneg (a := ((n - n₀ : ℕ) : ℝ)) (Nat.cast_nonneg _)]

private lemma sum_Ioc_blocks {M : Type*} [AddCommMonoid M] (a width : ℕ) (k : ℕ) (f : ℕ → M) :
    ∑ n ∈ Finset.Ioc a (a + k * width), f n =
      ∑ j ∈ Finset.range k, ∑ n ∈ Finset.Ioc (a + j * width) (a + (j + 1) * width), f n := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hle₁ : a ≤ a + k * width := Nat.le_add_right _ _
      have hle₂ : a + k * width ≤ a + (k + 1) * width := by
        nlinarith only [Nat.zero_le k, Nat.zero_le width]
      rw [← Finset.sum_Ioc_consecutive f hle₁ hle₂, ih, Finset.sum_range_succ]

private lemma card_Ioc_le (a b : ℕ) : (Finset.Ioc a b).card ≤ b - a := by
  simp [Nat.card_Ioc]

private lemma shortOpen_subdivide_bound
    (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) (α r_real : ℝ) (D M : ℕ) (hM : 0 < M)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + (D : ℝ)⌋₊, c n * phaseAux α n‖ ≤
      (∑ j ∈ Finset.range (D / M),
        ‖∑ n ∈ Finset.Ioc ⌊t + ((j * M : ℕ) : ℝ)⌋₊
          ⌊(t + ((j * M : ℕ) : ℝ)) + (M : ℝ)⌋₊, c n * phaseAux r_real n‖) +
      ((D / M : ℕ) : ℝ) * (2 * Real.pi * |α - r_real| * (M : ℝ) ^ 2) + (M : ℝ) := by
  classical
  let k : ℕ := D / M
  let a : ℕ := ⌊t⌋₊
  have hkM : k * M ≤ D := Nat.div_mul_le_self D M
  have hfloorD : ⌊t + (D : ℝ)⌋₊ = a + D := Nat.floor_add_natCast ht D
  have hsplit := Finset.sum_Ioc_consecutive (fun n => c n * phaseAux α n)
    (show a ≤ a + k * M from Nat.le_add_right _ _)
    (show a + k * M ≤ a + D from Nat.add_le_add_left hkM a)
  rw [hfloorD, ← hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [sum_Ioc_blocks a M k]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ j ∈ Finset.range k, ‖∑ n ∈ Finset.Ioc (a + j * M) (a + (j + 1) * M), c n * phaseAux α n‖
          ≤ ∑ j ∈ Finset.range k,
              (‖∑ n ∈ Finset.Ioc ⌊t + ((j * M : ℕ) : ℝ)⌋₊
                  ⌊(t + ((j * M : ℕ) : ℝ)) + (M : ℝ)⌋₊, c n * phaseAux r_real n‖ +
                2 * Real.pi * |α - r_real| * (M : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            let a₀ : ℕ := a + j * M
            have hleft_fl : ⌊t + ((j * M : ℕ) : ℝ)⌋₊ = a₀ := Nat.floor_add_natCast ht (j * M)
            have hright_fl : ⌊(t + ((j * M : ℕ) : ℝ)) + (M : ℝ)⌋₊ = a + (j + 1) * M := by
              have ht' : 0 ≤ t + ((j * M : ℕ) : ℝ) := by positivity
              rw [Nat.floor_add_natCast ht' M, hleft_fl]
              dsimp [a₀]
              ring
            rw [hleft_fl, hright_fl]
            have hdecomp :
                ∑ n ∈ Finset.Ioc a₀ (a + (j + 1) * M), c n * phaseAux α n =
                  phaseAux (α - r_real) a₀ *
                    (∑ n ∈ Finset.Ioc a₀ (a + (j + 1) * M), c n * phaseAux r_real n) +
                  ∑ n ∈ Finset.Ioc a₀ (a + (j + 1) * M),
                    c n * phaseAux r_real n * (phaseAux (α - r_real) n - phaseAux (α - r_real) a₀) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [phaseAux_sub α r_real n]
              ring
            rw [hdecomp]
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_phaseAux, one_mul]
            refine add_le_add le_rfl ?_
            refine (norm_sum_le _ _).trans ?_
            have hterm :
                ∑ n ∈ Finset.Ioc a₀ (a + (j + 1) * M),
                    ‖c n * phaseAux r_real n *
                      (phaseAux (α - r_real) n - phaseAux (α - r_real) a₀)‖
                  ≤ ∑ _n ∈ Finset.Ioc a₀ (a + (j + 1) * M),
                      (2 * Real.pi * |α - r_real| * (M : ℝ)) := by
              refine Finset.sum_le_sum fun n hn => ?_
              rcases Finset.mem_Ioc.mp hn with ⟨hnlo, hnhi⟩
              have hstep : a + (j + 1) * M = a₀ + M := by
                dsimp [a₀]
                ring
              have hn_diff : n - a₀ ≤ M := by
                rw [hstep] at hnhi
                omega
              have hle1 : ‖c n * phaseAux r_real n‖ ≤ 1 := by
                rw [norm_mul, norm_phaseAux, mul_one]
                exact hc n
              rw [norm_mul]
              calc
                ‖c n * phaseAux r_real n‖ *
                    ‖phaseAux (α - r_real) n - phaseAux (α - r_real) a₀‖
                    ≤ 1 * (2 * Real.pi * |α - r_real| * ((n - a₀ : ℕ) : ℝ)) :=
                  mul_le_mul hle1 (norm_phaseAux_sub_le (α - r_real) hnlo.le)
                    (norm_nonneg _) zero_le_one
                _ ≤ 2 * Real.pi * |α - r_real| * (M : ℝ) := by
                  rw [one_mul]
                  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn_diff) (by positivity)
            refine hterm.trans ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.Ioc a₀ (a + (j + 1) * M)).card : ℝ) ≤ (M : ℝ) := by
              have hstep : a + (j + 1) * M = a₀ + M := by
                dsimp [a₀]
                ring
              have hc' : (Finset.Ioc a₀ (a + (j + 1) * M)).card ≤ M := by
                rw [hstep]
                exact (card_Ioc_le a₀ (a₀ + M)).trans_eq (Nat.add_sub_cancel_left a₀ M)
              exact_mod_cast hc'
            calc
              ((Finset.Ioc a₀ (a + (j + 1) * M)).card : ℝ) *
                  (2 * Real.pi * |α - r_real| * (M : ℝ))
                  ≤ (M : ℝ) * (2 * Real.pi * |α - r_real| * (M : ℝ)) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = 2 * Real.pi * |α - r_real| * (M : ℝ) ^ 2 := by ring
      _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · refine (norm_sum_le _ _).trans ?_
    have hterm : ∑ n ∈ Finset.Ioc (a + k * M) (a + D), ‖c n * phaseAux α n‖ ≤
        ∑ _n ∈ Finset.Ioc (a + k * M) (a + D), (1 : ℝ) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [norm_mul, norm_phaseAux, mul_one]
      exact hc n
    refine hterm.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hrem : (Finset.Ioc (a + k * M) (a + D)).card ≤ M := by
      have hcard := card_Ioc_le (a + k * M) (a + D)
      have hdm : k * M + D % M = D := by
        dsimp [k]
        rw [mul_comm]
        exact Nat.div_add_mod D M
      have hlt_rem : D % M < M := Nat.mod_lt D hM
      omega
    exact_mod_cast hrem

private lemma intervalIntegrable_shortOpen_norm_comp
    (g : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ n, ‖g n‖ ≤ B)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (U : ℝ)
    {a b h : ℝ} (hab : a ≤ b) (hφ_le : ∀ t ∈ Set.Ioc a b, φ t ≤ U) :
    IntervalIntegrable (fun t : ℝ => ‖∑ n ∈ Finset.Ioc ⌊φ t⌋₊ ⌊φ t + h⌋₊, g n‖) volume a b := by
  let N : ℕ := ⌊U + h⌋₊
  let S : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.Icc 0 N, if (⌊φ t⌋₊ < n ∧ n ≤ ⌊φ t + h⌋₊) then g n else 0
  have hmeas_S : Measurable (fun t : ℝ => ‖S t‖) := by
    refine (Finset.measurable_sum (Finset.Icc 0 N) fun n _ => ?_).norm
    have h1 : MeasurableSet {t : ℝ | ⌊φ t⌋₊ < n} :=
      (Nat.measurable_floor.comp hφ) (MeasurableSet.of_discrete (s := Set.Iio n))
    have h2 : MeasurableSet {t : ℝ | n ≤ ⌊φ t + h⌋₊} :=
      (Nat.measurable_floor.comp (hφ.add_const h)) (MeasurableSet.of_discrete (s := Set.Ici n))
    exact measurable_const.ite (h1.inter h2) measurable_const
  have hint_S : IntervalIntegrable (fun t : ℝ => ‖S t‖) volume a b := by
    refine (intervalIntegrable_const (c := ((N + 1 : ℕ) : ℝ) * B)).mono_fun'
      hmeas_S.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun t _ => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ n ∈ Finset.Icc 0 N, ‖if (⌊φ t⌋₊ < n ∧ n ≤ ⌊φ t + h⌋₊) then g n else 0‖
          ≤ ∑ _n ∈ Finset.Icc 0 N, B := by
            refine Finset.sum_le_sum fun n _ => ?_
            split_ifs
            · exact hg n
            · simpa using hB
      _ = ((N + 1 : ℕ) : ℝ) * B := by simp [Nat.card_Icc]
  refine hint_S.congr_ae ?_
  refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun t ht => ?_)
  rw [Set.uIoc_of_le hab] at ht
  have hhi : ⌊φ t + h⌋₊ ≤ N := Nat.floor_mono (by linarith [hφ_le t ht])
  dsimp only [S]
  refine congrArg norm ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.zero_le, true_and]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨h.2.trans hhi, h.1, h.2⟩⟩

private lemma integral_shift_le
    (g : ℝ → ℝ) (B : ℝ) (hg : ∀ s, 0 ≤ s → 0 ≤ g s ∧ g s ≤ B)
    {Z a : ℝ} (hZ : 0 ≤ Z) (ha : 0 ≤ a)
    (hint : IntervalIntegrable g volume Z (2 * Z + a)) :
    (∫ t in Z..(2 * Z), g (t + a)) ≤ (∫ s in Z..(2 * Z), g s) + a * B := by
  have hint₁ : IntervalIntegrable g volume Z (2 * Z) :=
    hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
  have hint₂ : IntervalIntegrable g volume (2 * Z) (2 * Z + a) :=
    hint.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)) Set.right_mem_uIcc)
  have hint_shift : IntervalIntegrable g volume (Z + a) (2 * Z + a) :=
    hint.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)) Set.right_mem_uIcc)
  have hcomp : ∫ t in Z..(2 * Z), g (t + a) = ∫ s in (Z + a)..(2 * Z + a), g s :=
    intervalIntegral.integral_comp_add_right g a
  rw [hcomp]
  have hsplit : (∫ s in Z..(Z + a), g s) + ∫ s in (Z + a)..(2 * Z + a), g s =
      (∫ s in Z..(2 * Z), g s) + ∫ s in (2 * Z)..(2 * Z + a), g s := by
    have hL := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))) hint_shift
    have hR := intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂
    exact hL.trans hR.symm
  have hnn : 0 ≤ ∫ s in Z..(Z + a), g s :=
    intervalIntegral.integral_nonneg (by linarith) fun s hs => (hg s (by linarith [hs.1])).1
  have htail : ∫ s in (2 * Z)..(2 * Z + a), g s ≤ a * B := by
    have hconst : IntervalIntegrable (fun _ : ℝ => B) volume (2 * Z) (2 * Z + a) :=
      intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on (by linarith) hint₂ hconst
      fun s hs => (hg s (by linarith [hs.1])).2
    simpa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] using hmono
  linarith

private lemma largestPrime_mul_le_iff {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {y : ℝ} (hy : (d : ℝ) ≤ y) :
    ((max 1 ((d * m).primeFactors.sup id) : ℕ) : ℝ) ≤ y ↔
      ((max 1 (m.primeFactors.sup id) : ℕ) : ℝ) ≤ y := by
  have hpf : (d * m).primeFactors = d.primeFactors ∪ m.primeFactors :=
    Nat.primeFactors_mul hd.ne' hm.ne'
  have hsup : (d * m).primeFactors.sup id =
      max (d.primeFactors.sup id) (m.primeFactors.sup id) := by
    rw [hpf, Finset.sup_union]
  have hd_sup : d.primeFactors.sup id ≤ d := by
    refine Finset.sup_le fun p hp => ?_
    exact Nat.le_of_dvd hd (Nat.dvd_of_mem_primeFactors hp)
  have hd_max : ((max 1 (d.primeFactors.sup id) : ℕ) : ℝ) ≤ y := by
    have h1 : max 1 (d.primeFactors.sup id) ≤ d := max_le hd hd_sup
    exact (Nat.cast_le.mpr h1).trans hy
  have hmax_eq : ((max 1 ((d * m).primeFactors.sup id) : ℕ) : ℝ) =
      max ((max 1 (d.primeFactors.sup id) : ℕ) : ℝ) ((max 1 (m.primeFactors.sup id) : ℕ) : ℝ) := by
    have hnat : max 1 ((d * m).primeFactors.sup id) =
        max (max 1 (d.primeFactors.sup id)) (max 1 (m.primeFactors.sup id)) := by
      rw [hsup]
      omega
    rw [hnat, Nat.cast_max]
  rw [hmax_eq, max_le_iff]
  exact ⟨fun h => h.2, fun h => ⟨hd_max, h⟩⟩

private lemma floor_lt_mul_iff {x : ℝ} (hx : 0 ≤ x) {d m : ℕ} (hd : 0 < d) :
    ⌊x⌋₊ < d * m ↔ ⌊x / (d : ℝ)⌋₊ < m := by
  have hd₀ : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hxd : 0 ≤ x / (d : ℝ) := div_nonneg hx hd₀.le
  rw [Nat.floor_lt hx, Nat.floor_lt hxd, Nat.cast_mul, mul_comm (d : ℝ) (m : ℝ), div_lt_iff₀ hd₀]

private lemma mul_le_floor_iff {y : ℝ} (hy : 0 ≤ y) {d m : ℕ} (hd : 0 < d) :
    d * m ≤ ⌊y⌋₊ ↔ m ≤ ⌊y / (d : ℝ)⌋₊ := by
  have hd₀ : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hyd : 0 ≤ y / (d : ℝ) := div_nonneg hy hd₀.le
  rw [Nat.le_floor_iff hy, Nat.le_floor_iff hyd, Nat.cast_mul, mul_comm (d : ℝ) (m : ℝ),
    le_div_iff₀ hd₀]

private lemma residue_sum_eq_scaled_unit_sum
    {s M : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M)
    {q : ℕ} (hq : 0 < q) (b : ZMod q)
    (c : ℕ → ℂ)
    (hc : ∀ m ∈ Finset.Ioc ⌊s / (Nat.gcd b.val q : ℝ)⌋₊
        ⌊s / (Nat.gcd b.val q : ℝ) + M / (Nat.gcd b.val q : ℝ)⌋₊,
      c (Nat.gcd b.val q * m) = c m) :
    (∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + M⌋₊, if n % q = b.val then c n else 0) =
      ∑ m ∈ Finset.Ioc ⌊s / (Nat.gcd b.val q : ℝ)⌋₊
          ⌊s / (Nat.gcd b.val q : ℝ) + M / (Nat.gcd b.val q : ℝ)⌋₊,
        if (m : ZMod (q / Nat.gcd b.val q)) = ((b.val / Nat.gcd b.val q : ℕ) : ZMod (q / Nat.gcd b.val q))
        then c m else 0 := by
  classical
  let d : ℕ := Nat.gcd b.val q
  let q' : ℕ := q / d
  let b₀ : ℕ := b.val / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right b.val hq
  have hdq : d ∣ q := Nat.gcd_dvd_right b.val q
  have hdb : d ∣ b.val := Nat.gcd_dvd_left b.val q
  have hq_eq : q = d * q' := (Nat.mul_div_cancel' hdq).symm
  have hb_eq : b.val = d * b₀ := (Nat.mul_div_cancel' hdb).symm
  have : NeZero q := ⟨hq.ne'⟩
  have hq' : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
  have : NeZero q' := ⟨hq'.ne'⟩
  have hb_lt : b.val < q := ZMod.val_lt b
  have hb₀_lt : b₀ < q' := by
    have hmul : d * b₀ < d * q' := by
      rw [← hb_eq, ← hq_eq]
      exact hb_lt
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hzmod_iff (m : ℕ) : (m : ZMod q') = (b₀ : ZMod q') ↔ m % q' = b₀ := by
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hb₀_lt]
  have hd_mul_mod (m : ℕ) : (d * m) % q = d * (m % q') := by
    calc
      (d * m) % q = (d * m) % (d * q') := by rw [← hq_eq]
      _ = d * (m % q') := Nat.mul_mod_mul_left d m q'
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmIoc, hmz⟩
    rcases Finset.mem_Ioc.mp hmIoc with ⟨hmlo, hmhi⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (floor_lt_mul_iff hs hd).mpr hmlo
    · have hadd : s / (d : ℝ) + M / (d : ℝ) = (s + M) / (d : ℝ) := (add_div s M (d : ℝ)).symm
      rw [hadd] at hmhi
      exact (mul_le_floor_iff (by linarith) hd).mpr hmhi
    · rw [hd_mul_mod m, hb_eq, (hzmod_iff m).mp hmz]
  · intro m₁ _ m₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hd heq
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIoc, hmod⟩
    rcases Finset.mem_Ioc.mp hnIoc with ⟨hnlo, hnhi⟩
    have hd_dvd_n : d ∣ n := by
      have hdiv : q * (n / q) + n % q = n := Nat.div_add_mod n q
      rw [hmod] at hdiv
      rw [← hdiv]
      exact dvd_add (hdq.trans (dvd_mul_right q _)) hdb
    rcases hd_dvd_n with ⟨m, rfl⟩
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
    · exact (floor_lt_mul_iff hs hd).mp hnlo
    · have hadd : s / (d : ℝ) + M / (d : ℝ) = (s + M) / (d : ℝ) := (add_div s M (d : ℝ)).symm
      rw [hadd]
      exact (mul_le_floor_iff (by linarith) hd).mp hnhi
    · rw [hd_mul_mod m, hb_eq] at hmod
      exact (hzmod_iff m).mpr (Nat.eq_of_mul_eq_mul_left hd hmod)
  · intro m hm
    exact (hc m (Finset.mem_filter.mp hm).1).symm

private lemma card_dirichletCharacter_eq_totient (q' : ℕ) [NeZero q'] :
    Fintype.card (DirichletCharacter ℂ q') = q'.totient := by
  have : NeZero (Monoid.exponent (ZMod q')ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero ((Monoid.exponent (ZMod q')ˣ : ℕ) : ℂ) := ⟨by exact_mod_cast NeZero.ne _⟩
  rw [← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q'

private lemma rpow_inv_le_sqrt {x : ℝ} {A : ℕ} (hx : 1 ≤ x) (hA : 2 ≤ A) :
    x ^ (1 / (A : ℝ)) ≤ x ^ (1 / 2 : ℝ) := by
  refine Real.rpow_le_rpow_of_exponent_le hx ?_
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hA)

private lemma appendix_bounds (A : ℕ) (hA : 10000 ≤ A) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (u Z : ℝ) (D : ℕ),
      u ∈ Set.Icc (1 : ℝ) (Real.log (Real.log X)) → 0 < Z → 0 < D →
      |Real.log (Z / X)| ≤ 104 * (Real.log X) ^ (1 / (A : ℝ)) →
      (1 / 2 : ℝ) * ((Real.log X) ^ (1 / (A : ℝ))) ^ (199 / 200 : ℝ) ≤ Real.log D →
      Real.log D ≤ 2 * (Real.log X) ^ (1 / (A : ℝ)) →
      4 ≤ Real.log D ∧
      2 * (Nat.factorial 21 : ℝ) ≤ Real.log D ∧
      2 ≤ (D : ℝ) * (Real.log D) ^ (-20 : ℝ) ∧
      2 ≤ (D : ℝ) * (Real.log D) ^ (-10 : ℝ) ∧
      (D : ℝ) ≤ Z ∧
      (Real.log D) * ((D : ℝ) / Z) ≤ (Real.log D) ^ (-1 / 10 : ℝ) ∧
      Real.sqrt (Real.log D) ≤ X ^ (1 / u) := by
  let L₀ : ℝ := max ((4 * (Nat.factorial 21 : ℝ)) ^ (2 * A)) 1000000
  refine ⟨Real.exp L₀, ?_⟩
  intro X hX u Z D hu hZ hD hZX hDlo hDhi
  have hL : L₀ ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos L₀) hX
    simpa only [Real.log_exp] using h
  have hL_ge_big : (4 * (Nat.factorial 21 : ℝ)) ^ (2 * A) ≤ Real.log X :=
    (le_max_left _ _).trans hL
  have hL_ge_mill : (1000000 : ℝ) ≤ Real.log X := (le_max_right _ _).trans hL
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hLpos : 0 < Real.log X := by linarith
  have hL1 : 1 ≤ Real.log X := by linarith
  let G : ℝ := (Real.log X) ^ (1 / (A : ℝ))
  have hA2 : 2 ≤ A := by omega
  have hG1 : 1 ≤ G := Real.one_le_rpow hL1 (by positivity)
  have hG_sqrt : G ≤ Real.sqrt (Real.log X) := by
    rw [Real.sqrt_eq_rpow]
    exact rpow_inv_le_sqrt hL1 hA2
  have hL_sqrt : (1000 : ℝ) ≤ Real.sqrt (Real.log X) := by
    calc
      (1000 : ℝ) = Real.sqrt ((1000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (Real.log X) := Real.sqrt_le_sqrt (by linarith)
  have hG_le_L_half : G ≤ (1 / 1000 : ℝ) * Real.log X := by
    have hsq : Real.sqrt (Real.log X) ^ 2 = Real.log X := Real.sq_sqrt hLpos.le
    calc
      G ≤ Real.sqrt (Real.log X) := hG_sqrt
      _ = (1 / 1000 : ℝ) * (1000 * Real.sqrt (Real.log X)) := by ring
      _ ≤ (1 / 1000 : ℝ) * (Real.sqrt (Real.log X) * Real.sqrt (Real.log X)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul_of_nonneg_right hL_sqrt (Real.sqrt_nonneg _)
      _ = (1 / 1000 : ℝ) * Real.log X := by rw [← sq, hsq]
  have h21_pos : (0 : ℝ) < 4 * (Nat.factorial 21 : ℝ) := by positivity
  have hG_half : 4 * (Nat.factorial 21 : ℝ) ≤ G ^ (1 / 2 : ℝ) := by
    have hexp : G ^ (1 / 2 : ℝ) = (Real.log X) ^ (1 / ((2 * A : ℕ) : ℝ)) := by
      dsimp [G]
      rw [← Real.rpow_mul hLpos.le]
      congr 1
      push_cast
      ring
    rw [hexp]
    calc
      4 * (Nat.factorial 21 : ℝ)
          = ((4 * (Nat.factorial 21 : ℝ)) ^ (2 * A)) ^ (1 / ((2 * A : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h21_pos.le]
            have hne : ((2 * A : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * A ≠ 0)
            rw [mul_one_div_cancel hne, Real.rpow_one]
      _ ≤ (Real.log X) ^ (1 / ((2 * A : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hL_ge_big (by positivity)
  have hlogD_21 : 2 * (Nat.factorial 21 : ℝ) ≤ Real.log D := by
    have h1 : G ^ (1 / 2 : ℝ) ≤ G ^ (199 / 200 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hG1 (by norm_num)
    calc
      2 * (Nat.factorial 21 : ℝ) = (1 / 2 : ℝ) * (4 * (Nat.factorial 21 : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * G ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hG_half (by norm_num)
      _ ≤ (1 / 2 : ℝ) * G ^ (199 / 200 : ℝ) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ Real.log D := hDlo
  have h21_ge2 : (2 : ℝ) ≤ (Nat.factorial 21 : ℝ) := by
    have : 2 ≤ Nat.factorial 21 := by
      exact Nat.self_le_factorial 21 |>.trans' (by omega)
    exact_mod_cast this
  have hlogD_ge4 : 4 ≤ Real.log D := by linarith
  have hlogD_ge1 : 1 ≤ Real.log D := by linarith
  have hlogD_pos : 0 < Real.log D := by linarith
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hD_M : 2 ≤ (D : ℝ) * (Real.log D) ^ (-20 : ℝ) := by
    have hpow := Real.pow_div_factorial_le_exp (Real.log D) hlogD_pos.le 21
    rw [Real.exp_log hD_pos_r] at hpow
    have hpow20 : 0 < (Real.log D) ^ (20 : ℕ) := pow_pos hlogD_pos 20
    have hdiv : (Real.log D) ^ 21 / (Nat.factorial 21 : ℝ) / (Real.log D) ^ (20 : ℕ) =
        Real.log D / (Nat.factorial 21 : ℝ) := by
      rw [pow_succ]
      field_simp [hlogD_pos.ne']
    have hneg20 : (Real.log D) ^ (-20 : ℝ) = ((Real.log D) ^ (20 : ℕ))⁻¹ := by
      rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogD_pos.le,
        Real.rpow_natCast]
    rw [hneg20, ← div_eq_mul_inv]
    calc
      (2 : ℝ) ≤ Real.log D / (Nat.factorial 21 : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact hlogD_21
      _ = (Real.log D) ^ 21 / (Nat.factorial 21 : ℝ) / (Real.log D) ^ (20 : ℕ) := hdiv.symm
      _ ≤ (D : ℝ) / (Real.log D) ^ (20 : ℕ) := div_le_div_of_nonneg_right hpow hpow20.le
  have hD_Q : 2 ≤ (D : ℝ) * (Real.log D) ^ (-10 : ℝ) := by
    refine hD_M.trans (mul_le_mul_of_nonneg_left ?_ hD_pos_r.le)
    exact Real.rpow_le_rpow_of_exponent_le hlogD_ge1 (by norm_num)
  have hlogDZ : Real.log ((D : ℝ) / Z) ≤ -(1 / 2 : ℝ) * Real.log X := by
    have hZ_log : Real.log X - Real.log Z ≤ 104 * G := by
      have h1 := (abs_le.mp hZX).1
      rw [Real.log_div hZ.ne' hXpos.ne'] at h1
      linarith
    have hD_hi' : Real.log D ≤ 2 * G := hDhi
    rw [Real.log_div hD_pos_r.ne' hZ.ne']
    have hG106 : 106 * G ≤ (1 / 2 : ℝ) * Real.log X := by
      have := mul_le_mul_of_nonneg_left hG_le_L_half (by norm_num : (0 : ℝ) ≤ 106)
      linarith
    linarith
  have hD_le_Z : (D : ℝ) ≤ Z := by
    have hle0 : Real.log ((D : ℝ) / Z) ≤ 0 := by linarith
    have hexp := Real.exp_le_exp.mpr hle0
    rw [Real.exp_log (div_pos hD_pos_r hZ), Real.exp_zero] at hexp
    exact (div_le_one hZ).mp hexp
  have hD_div_Z : (D : ℝ) / Z ≤ 8 / (Real.log X) ^ 2 := by
    have hexp_neg : (D : ℝ) / Z ≤ Real.exp (-(1 / 2 : ℝ) * Real.log X) := by
      simpa only [Real.exp_log (div_pos hD_pos_r hZ)] using Real.exp_le_exp.mpr hlogDZ
    let y : ℝ := (1 / 2 : ℝ) * Real.log X
    have hy_pos : 0 < y := by dsimp [y]; linarith
    have hexp_inv : Real.exp (-y) ≤ 2 / y ^ 2 := by
      have hpow2 := Real.pow_div_factorial_le_exp y hy_pos.le 2
      have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [hfac2] at hpow2
      have h2pos : 0 < y ^ 2 / 2 := by positivity
      rw [Real.exp_neg]
      calc
        (Real.exp y)⁻¹ ≤ (y ^ 2 / 2)⁻¹ := inv_anti₀ h2pos hpow2
        _ = 2 / y ^ 2 := by rw [inv_div]
    have hy2 : 2 / y ^ 2 = 8 / (Real.log X) ^ 2 := by
      dsimp [y]
      ring
    have hexp_inv' : Real.exp (-(1 / 2 : ℝ) * Real.log X) ≤ 8 / (Real.log X) ^ 2 := by
      have hneg : -(1 / 2 : ℝ) * Real.log X = -y := by dsimp [y]; ring
      rw [hneg]
      exact hexp_inv.trans_eq hy2
    exact hexp_neg.trans hexp_inv'
  have hlogD_small : Real.log D ≤ (1 / 100 : ℝ) * Real.log X := by
    have h1 : 2 * G ≤ (2 / 1000 : ℝ) * Real.log X := by linarith [hG_le_L_half]
    linarith
  have hDZ_scaled : (Real.log D) * ((D : ℝ) / Z) ≤ (Real.log D) ^ (-1 / 10 : ℝ) := by
    have h1 : Real.log D * ((D : ℝ) / Z) ≤ ((1 / 100 : ℝ) * Real.log X) * (8 / (Real.log X) ^ 2) :=
      mul_le_mul hlogD_small hD_div_Z (by positivity) (by linarith)
    have h2 : ((1 / 100 : ℝ) * Real.log X) * (8 / (Real.log X) ^ 2) =
        (8 / 100 : ℝ) * (Real.log X)⁻¹ := by
      field_simp [hLpos.ne']
    have h3 : (8 / 100 : ℝ) * (Real.log X)⁻¹ ≤ (Real.log D)⁻¹ := by
      have hLinv : (Real.log X)⁻¹ ≤ (Real.log D)⁻¹ :=
        inv_anti₀ hlogD_pos (hlogD_small.trans (by linarith))
      nlinarith [inv_nonneg.mpr hlogD_pos.le, hLinv]
    have hDinv : (Real.log D)⁻¹ ≤ (Real.log D) ^ (-1 / 10 : ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hlogD_ge1 (by norm_num)
    exact h1.trans (h2 ▸ h3.trans hDinv)
  have hsqrt_le_X : Real.sqrt (Real.log D) ≤ X ^ (1 / u) := by
    have hlogD_le_L : Real.log D ≤ Real.log X := hlogD_small.trans (by linarith)
    have hlogD_sqrt_le_L : Real.sqrt (Real.log D) ≤ Real.log X := by
      have h1 : Real.sqrt (Real.log D) ≤ Real.log D := by
        rw [Real.sqrt_le_left hlogD_pos.le]
        exact le_self_pow₀ hlogD_ge1 (by norm_num)
      exact h1.trans hlogD_le_L
    have hsqrt_pos : 0 < Real.sqrt (Real.log D) := Real.sqrt_pos.mpr hlogD_pos
    have hlog_sqrt : Real.log (Real.sqrt (Real.log D)) ≤ Real.log (Real.log X) :=
      Real.log_le_log hsqrt_pos hlogD_sqrt_le_L
    have hL4_pos : 0 < (Real.log X) ^ (1 / 4 : ℝ) := by positivity
    have hL4_ge : (10 : ℝ) ≤ (Real.log X) ^ (1 / 4 : ℝ) := by
      calc
        (10 : ℝ) = ((10000 : ℝ)) ^ (1 / 4 : ℝ) := by norm_num
        _ ≤ (Real.log X) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have hlogL_le : Real.log (Real.log X) ≤ 4 * (Real.log X) ^ (1 / 4 : ℝ) := by
      have hsplit : Real.log (Real.log X) = 4 * Real.log ((Real.log X) ^ (1 / 4 : ℝ)) := by
        rw [Real.log_rpow hLpos]
        ring
      rw [hsplit]
      have h1 := Real.log_le_sub_one_of_pos hL4_pos
      linarith
    have hlogL_sq : Real.log (Real.log X) ^ 2 ≤ Real.log X := by
      have hll_pos : 0 ≤ Real.log (Real.log X) :=
        Real.log_nonneg (by linarith)
      have hsq1 : Real.log (Real.log X) ^ 2 ≤ (4 * (Real.log X) ^ (1 / 4 : ℝ)) ^ 2 := by
        nlinarith only [hll_pos, hlogL_le]
      have hrpow_sq : ((Real.log X) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (Real.log X) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hLpos.le, Real.sqrt_eq_rpow]
        congr 1
        norm_num
      have hrpow_calc : (4 * (Real.log X) ^ (1 / 4 : ℝ)) ^ 2 = 16 * Real.sqrt (Real.log X) := by
        calc
          (4 * (Real.log X) ^ (1 / 4 : ℝ)) ^ 2 = 16 * ((Real.log X) ^ (1 / 4 : ℝ)) ^ 2 := by ring
          _ = 16 * Real.sqrt (Real.log X) := by rw [hrpow_sq]
      have h16_le : 16 * Real.sqrt (Real.log X) ≤ Real.log X := by
        have hsq := Real.sq_sqrt hLpos.le
        nlinarith only [hL_sqrt, hsq]
      exact hsq1.trans (hrpow_calc ▸ h16_le)
    have hll_pos : 0 < Real.log (Real.log X) := by
      have hgt1 : Real.log (Real.exp 1) < Real.log (Real.log X) :=
        Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      rw [Real.log_exp] at hgt1
      exact zero_lt_one.trans hgt1
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have hlog_chain : Real.log (Real.sqrt (Real.log D)) ≤ Real.log (X ^ (1 / u)) := by
      rw [Real.log_rpow hXpos, one_div_mul_eq_div]
      calc
        Real.log (Real.sqrt (Real.log D)) ≤ Real.log (Real.log X) := hlog_sqrt
        _ ≤ Real.log X / Real.log (Real.log X) := by
            rw [le_div_iff₀ hll_pos, ← sq]
            exact hlogL_sq
        _ ≤ Real.log X / u := div_le_div_of_nonneg_left hLpos.le hu_pos hu.2
    have hexp := Real.exp_le_exp.mpr hlog_chain
    rwa [Real.exp_log hsqrt_pos, Real.exp_log (Real.rpow_pos_of_pos hXpos _)] at hexp
  exact ⟨hlogD_ge4, hlogD_21, hD_M, hD_Q, hD_le_Z, hDZ_scaled, hsqrt_le_X⟩

end MajorResidueSubdivisionAux

theorem Conjectures.Erdos.AdjacentSmoothLogpowerMajorResidueSubdivision : (by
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
    let phase (t : ℝ) (k : ℕ) : ℂ :=
      Complex.exp (((2 * Real.pi * t * (k : ℝ)) : ℂ) * Complex.I)
    let dirichletCap (D : ℕ) : ℕ := ⌊(D : ℝ) * (Real.log D) ^ (-10 : ℝ)⌋₊
    let Approximates (D : ℕ) (α : ℝ) (r : ℚ) : Prop :=
      r.den ≤ dirichletCap D ∧ |α - (r : ℝ)| ≤ 1 / ((r.den : ℝ) * dirichletCap D)
    let shortFourierIntegral (X u Z : ℝ) (D : ℕ) (α : ℝ) : ℝ :=
      (∫ t in Z..(2*Z), ‖shortOpen (fun n => (frozenCenteredLabel X u n : ℂ) * phase α n)
          t (D : ℝ)‖) / (Z * D)
    let ArcRate (A : ℕ) (denominator : ℕ → ℕ → Prop) : Prop :=
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in Filter.atTop, ∀ (u Z : ℝ) (D : ℕ), AppendixWindow A X u Z D →
        ∀ (α : ℝ) (r : ℚ), Approximates D α r → denominator D r.den →
          shortFourierIntegral X u Z D α ≤ K * (Real.log D) ^ (-1/10 : ℝ)
    let MajorArcRate (A : ℕ) : Prop := ArcRate A (fun D q => (q : ℝ) ≤ Real.sqrt (Real.log D))
    let RationalResidues : Prop := ∀ (S : Finset ℕ) (a : ℕ → ℂ)
        (q : ℕ) [NeZero q] (r : ℤ),
        ‖∑ n ∈ S, a n * phase ((r : ℝ) / q) n‖ ≤
          ∑ b : ZMod q, ‖∑ n ∈ S, if n % q = b.val then a n else 0‖
    let UnitCharacters : Prop := ∀ (S : Finset ℕ) (v : ℕ → ℂ)
        (q : ℕ) [NeZero q] (b : ZMod q) (hb : IsUnit b),
        ‖∑ n ∈ S, if (n : ZMod q) = b then v n else 0‖ ≤
          (q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
            ‖∑ n ∈ S, v n * χ (n : ZMod q)‖
    RationalResidues → UnitCharacters → CharacterRate A true → CharacterRate A false → MajorArcRate A) := by
  classical
  intro rho A hA hrho
  dsimp only
  intro hRat hUnit hCharT hCharF
  rcases hCharT with ⟨K₁, hK₁, hEv₁⟩
  rcases hCharF with ⟨K₂, hK₂, hEv₂⟩
  obtain ⟨X₀, hX₀⟩ := MajorResidueSubdivisionAux.appendix_bounds A hA
  let Kc : ℝ := max K₁ K₂
  have hKc : 0 < Kc := lt_of_lt_of_le hK₁ (le_max_left _ _)
  refine ⟨Kc + 4 * Real.pi + 2, by positivity, ?_⟩
  filter_upwards [hEv₁, hEv₂, Filter.eventually_ge_atTop X₀] with X hRateT hRateF hX
  intro u Z D hWin α r hApprox hDen
  rcases hWin with ⟨hu, hZ, hD, hZX, hDlo, hDhi⟩
  obtain ⟨_, _, hD_M, hD_Q, _, hDZ_scaled, hsqrt_le_X⟩ :=
    hX₀ X hX u Z D hu hZ hD hZX hDlo hDhi
  have hlogD1 : 1 ≤ Real.log D := by linarith
  have hlogD_pos : 0 < Real.log D := by linarith
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  let M : ℕ := ⌊(D : ℝ) * (Real.log D) ^ (-20 : ℝ)⌋₊
  have hM_ge2 : 2 ≤ M := Nat.le_floor hD_M
  have hM_pos : 0 < M := by omega
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hM_le : (M : ℝ) ≤ (D : ℝ) * (Real.log D) ^ (-20 : ℝ) := Nat.floor_le (by positivity)
  let Q : ℕ := ⌊(D : ℝ) * (Real.log D) ^ (-10 : ℝ)⌋₊
  have hQ_ge2 : 2 ≤ Q := Nat.le_floor hD_Q
  have hQ_pos : 0 < Q := by omega
  have hQ_pos_r : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hQ_lo : (1 / 2 : ℝ) * ((D : ℝ) * (Real.log D) ^ (-10 : ℝ)) ≤ (Q : ℝ) := by
    have hlt : (D : ℝ) * (Real.log D) ^ (-10 : ℝ) - 1 < (Q : ℝ) :=
      Nat.sub_one_lt_floor _
    linarith
  let c : ℕ → ℂ := fun n =>
    (((if ((max (1 : ℕ) (n.primeFactors.sup id) : ℕ) : ℝ) ≤ X ^ (1 / u) then (1 : ℝ) else 0) - rho u : ℝ) : ℂ)
  have hc_norm : ∀ n, ‖c n‖ ≤ 1 := by
    intro n
    dsimp [c]
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hru := hrho u
    split_ifs
    · exact abs_le.mpr ⟨by linarith [hru.2], by linarith [hru.1]⟩
    · exact abs_le.mpr ⟨by linarith [hru.2], by linarith [hru.1]⟩
  let q : ℕ := r.den
  have hq_pos : 0 < q := r.pos
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hq_le_sqrt : (q : ℝ) ≤ Real.sqrt (Real.log D) := hDen
  let k : ℕ := D / M
  have hkM : (k : ℝ) * (M : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self D M
  have hpoint (t : ℝ) (ht : 0 ≤ t) :
      ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + (D : ℝ)⌋₊, c n * MajorResidueSubdivisionAux.phaseAux α n‖ ≤
        (∑ j ∈ Finset.range k, ∑ b : ZMod q,
          ‖∑ n ∈ Finset.Ioc ⌊t + ((j * M : ℕ) : ℝ)⌋₊
              ⌊(t + ((j * M : ℕ) : ℝ)) + (M : ℝ)⌋₊,
            if n % q = b.val then c n else 0‖) +
        ((k : ℝ) * (2 * Real.pi * |α - (r : ℝ)| * (M : ℝ) ^ 2) + (M : ℝ)) := by
    have hsub := MajorResidueSubdivisionAux.shortOpen_subdivide_bound c hc_norm α (r : ℝ) D M hM_pos ht
    refine hsub.trans ?_
    rw [add_assoc]
    refine add_le_add ?_ le_rfl
    refine Finset.sum_le_sum fun j _ => ?_
    have hr_cast : (r : ℝ) = (r.num : ℝ) / (q : ℝ) := Rat.cast_def r
    have hrat := hRat (Finset.Ioc ⌊t + ((j * M : ℕ) : ℝ)⌋₊
      ⌊(t + ((j * M : ℕ) : ℝ)) + (M : ℝ)⌋₊) c q r.num
    simpa only [hr_cast, MajorResidueSubdivisionAux.phaseAux] using hrat
  let Bsum (b : ZMod q) : ℝ → ℝ := fun s =>
    ‖∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + (M : ℝ)⌋₊, if n % q = b.val then c n else 0‖
  have hB_bound (b : ZMod q) : ∀ s, 0 ≤ s → 0 ≤ Bsum b s ∧ Bsum b s ≤ (M : ℝ) := by
    intro s hs
    refine ⟨norm_nonneg _, ?_⟩
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + (M : ℝ)⌋₊, ‖if n % q = b.val then c n else 0‖ ≤
        ∑ _n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + (M : ℝ)⌋₊, (1 : ℝ) := by
      refine Finset.sum_le_sum fun n _ => ?_
      split_ifs
      · exact hc_norm n
      · simp
    refine hterm.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.Ioc ⌊s⌋₊ ⌊s + (M : ℝ)⌋₊).card ≤ M := by
      rw [Nat.floor_add_natCast hs M]
      exact (MajorResidueSubdivisionAux.card_Ioc_le ⌊s⌋₊ (⌊s⌋₊ + M)).trans_eq
        (Nat.add_sub_cancel_left _ _)
    exact_mod_cast hcard
  have hB_int (b : ZMod q) (a : ℝ) (_ha : 0 ≤ a) :
      IntervalIntegrable (Bsum b) MeasureTheory.volume Z (2 * Z + a) :=
    MajorResidueSubdivisionAux.intervalIntegrable_shortOpen_norm_comp
      (fun n => if n % q = b.val then c n else 0) 1 zero_le_one
      (fun n => by split_ifs; exact hc_norm n; simp)
      id measurable_id (2 * Z + a) (by linarith) (fun _ ht => ht.2)
  have hint_lhs :
      IntervalIntegrable
        (fun t : ℝ => ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + (D : ℝ)⌋₊,
          c n * MajorResidueSubdivisionAux.phaseAux α n‖)
        MeasureTheory.volume Z (2 * Z) :=
    MajorResidueSubdivisionAux.intervalIntegrable_shortOpen_norm_comp
      (fun n => c n * MajorResidueSubdivisionAux.phaseAux α n) 1 zero_le_one
      (fun n => by
        rw [norm_mul, MajorResidueSubdivisionAux.norm_phaseAux, mul_one]
        exact hc_norm n)
      id measurable_id (2 * Z) (by linarith) (fun _ ht => ht.2)
  have hint_shift_fn (j : ℕ) (b : ZMod q) :
      IntervalIntegrable (fun t : ℝ => Bsum b (t + ((j * M : ℕ) : ℝ)))
        MeasureTheory.volume Z (2 * Z) :=
    MajorResidueSubdivisionAux.intervalIntegrable_shortOpen_norm_comp
      (fun n => if n % q = b.val then c n else 0) 1 zero_le_one
      (fun n => by split_ifs; exact hc_norm n; simp)
      (fun t => t + ((j * M : ℕ) : ℝ)) (measurable_id.add_const _)
      (2 * Z + ((j * M : ℕ) : ℝ)) (by linarith) (fun t ht => by linarith [ht.2])
  have hint_inner (j : ℕ) :
      IntervalIntegrable (fun t : ℝ => ∑ b : ZMod q, Bsum b (t + ((j * M : ℕ) : ℝ)))
        MeasureTheory.volume Z (2 * Z) := by
    convert IntervalIntegrable.sum Finset.univ (fun b _ => hint_shift_fn j b) using 1
    ext t
    simp
  have hint_outer_sum :
      IntervalIntegrable
        (fun t : ℝ => ∑ j ∈ Finset.range k, ∑ b : ZMod q, Bsum b (t + ((j * M : ℕ) : ℝ)))
        MeasureTheory.volume Z (2 * Z) := by
    convert IntervalIntegrable.sum (Finset.range k) (fun j _ => hint_inner j) using 1
    ext t
    simp
  have hint_outer :
      IntervalIntegrable
        (fun t : ℝ => (∑ j ∈ Finset.range k, ∑ b : ZMod q, Bsum b (t + ((j * M : ℕ) : ℝ))) +
          ((k : ℝ) * (2 * Real.pi * |α - (r : ℝ)| * (M : ℝ) ^ 2) + (M : ℝ)))
        MeasureTheory.volume Z (2 * Z) :=
    hint_outer_sum.add intervalIntegrable_const
  have hint_total :
      (∫ t in Z..(2 * Z),
          ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + (D : ℝ)⌋₊, c n * MajorResidueSubdivisionAux.phaseAux α n‖) ≤
        (∑ j ∈ Finset.range k, ∑ b : ZMod q, ∫ t in Z..(2 * Z), Bsum b (t + ((j * M : ℕ) : ℝ))) +
        Z * ((k : ℝ) * (2 * Real.pi * |α - (r : ℝ)| * (M : ℝ) ^ 2) + (M : ℝ)) := by
    have hmono := intervalIntegral.integral_mono_on (by linarith) hint_lhs hint_outer
      fun t ht => hpoint t (by linarith [ht.1])
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_add hint_outer_sum intervalIntegrable_const]
    rw [intervalIntegral.integral_finsetSum (fun j _ => hint_inner j)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      exact intervalIntegral.integral_finsetSum fun b _ => hint_shift_fn j b
    · rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * Z - Z = Z by ring]
  have hB_single (b : ZMod q) :
      (∫ s in Z..(2 * Z), Bsum b s) ≤ (Z * (M : ℝ)) * Kc * (Real.log D) ^ (-4 / 5 : ℝ) := by
    let d : ℕ := Nat.gcd b.val q
    have hd : 0 < d := Nat.gcd_pos_of_pos_right b.val hq_pos
    have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hdq : d ∣ q := Nat.gcd_dvd_right b.val q
    let q' : ℕ := q / d
    have hq' : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq_pos hdq) hd
    have : NeZero q' := ⟨hq'.ne'⟩
    let b' : ZMod q' := ((b.val / d : ℕ) : ZMod q')
    have hb'_unit : IsUnit b' :=
      (ZMod.isUnit_iff_coprime (b.val / d) q').mpr (Nat.coprime_div_gcd_div_gcd hd)
    have hd_le_y : (d : ℝ) ≤ X ^ (1 / u) := by
      have hdq_r : (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd hq_pos hdq
      exact hdq_r.trans (hq_le_sqrt.trans hsqrt_le_X)
    have hc_scale (s : ℝ) (m : ℕ)
        (hm : m ∈ Finset.Ioc ⌊s / (d : ℝ)⌋₊ ⌊s / (d : ℝ) + (M : ℝ) / (d : ℝ)⌋₊) :
        c (d * m) = c m := by
      have hm_pos : 0 < m := by
        have := (Finset.mem_Ioc.mp hm).1
        omega
      dsimp [c]
      congr 1
      congr 1
      exact if_congr (MajorResidueSubdivisionAux.largestPrime_mul_le_iff hd hm_pos hd_le_y) rfl rfl
    have hpt_char (s : ℝ) (hs : 0 ≤ s) :
        Bsum b s ≤ (q'.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ q',
          ‖∑ m ∈ Finset.Ioc ⌊s / (d : ℝ)⌋₊ ⌊s / (d : ℝ) + (M : ℝ) / (d : ℝ)⌋₊,
            c m * χ (m : ZMod q')‖ := by
      dsimp [Bsum]
      rw [MajorResidueSubdivisionAux.residue_sum_eq_scaled_unit_sum hs hM_pos_r.le hq_pos b c
        (fun m hm => hc_scale s m hm)]
      exact hUnit _ c q' b' hb'_unit
    let W : DirichletCharacter ℂ q' → ℝ → ℝ := fun χ t =>
      ‖∑ m ∈ Finset.Ioc ⌊t⌋₊ ⌊t + (M : ℝ) / (d : ℝ)⌋₊, c m * χ (m : ZMod q')‖
    have hW_int (χ : DirichletCharacter ℂ q') :
        IntervalIntegrable (fun s : ℝ => W χ (s / (d : ℝ))) MeasureTheory.volume Z (2 * Z) :=
      MajorResidueSubdivisionAux.intervalIntegrable_shortOpen_norm_comp
        (fun m => c m * χ (m : ZMod q')) 1 zero_le_one
        (fun m => by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hc_norm m)).trans (χ.norm_le_one m))
        (fun s => s / (d : ℝ)) (measurable_id.div_const _)
        ((2 * Z) / (d : ℝ)) (by linarith)
        (fun s hs => div_le_div_of_nonneg_right hs.2 hd_pos_r.le)
    have hB_int_Z : IntervalIntegrable (Bsum b) MeasureTheory.volume Z (2 * Z) := by
      simpa only [add_zero] using hB_int b 0 le_rfl
    have hsum_char :
        IntervalIntegrable (fun s : ℝ => ∑ χ : DirichletCharacter ℂ q', W χ (s / (d : ℝ)))
          MeasureTheory.volume Z (2 * Z) := by
      convert IntervalIntegrable.sum Finset.univ (fun χ _ => hW_int χ) using 1
      ext s
      simp
    have hsum_int :
        IntervalIntegrable
          (fun s : ℝ => (q'.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ q', W χ (s / (d : ℝ)))
          MeasureTheory.volume Z (2 * Z) :=
      hsum_char.const_mul _
    have hmono := intervalIntegral.integral_mono_on (by linarith) hB_int_Z hsum_int
      fun s hs => hpt_char s (by linarith [hs.1])
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun χ _ => hW_int χ)] at hmono
    have hsingle_char (χ : DirichletCharacter ℂ q') :
        ∫ s in Z..(2 * Z), W χ (s / (d : ℝ)) ≤
          (Z * (M : ℝ)) * Kc * (Real.log D) ^ (-4 / 5 : ℝ) := by
      have hcomp := intervalIntegral.integral_comp_div (W χ) hd_pos_r.ne' (a := Z) (b := 2 * Z)
      rw [smul_eq_mul, show (2 * Z) / (d : ℝ) = 2 * (Z / (d : ℝ)) by ring] at hcomp
      rw [hcomp]
      have hchar_bound :
          (∫ s in (Z / (d : ℝ))..(2 * (Z / (d : ℝ))), W χ s) /
              ((Z / (d : ℝ)) * ((M : ℝ) / (d : ℝ))) ≤ Kc * (Real.log D) ^ (-4 / 5 : ℝ) := by
        by_cases hχ : χ = 1
        · have hR := hRateT u Z D ⟨hu, hZ, hD, hZX, hDlo, hDhi⟩ q d hq_pos hq_le_sqrt hd hdq χ
            ⟨fun _ => rfl, fun _ => hχ⟩
          exact hR.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · have hR := hRateF u Z D ⟨hu, hZ, hD, hZX, hDlo, hDhi⟩ q d hq_pos hq_le_sqrt hd hdq χ
            ⟨fun h => False.elim (hχ h), fun h => Bool.noConfusion h⟩
          exact hR.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      have hden_pos : 0 < (Z / (d : ℝ)) * ((M : ℝ) / (d : ℝ)) := by positivity
      have hint_eq := (div_le_iff₀ hden_pos).mp hchar_bound
      calc
        (d : ℝ) * ∫ s in (Z / (d : ℝ))..(2 * (Z / (d : ℝ))), W χ s
            ≤ (d : ℝ) * (Kc * (Real.log D) ^ (-4 / 5 : ℝ) * ((Z / (d : ℝ)) * ((M : ℝ) / (d : ℝ)))) :=
              mul_le_mul_of_nonneg_left hint_eq hd_pos_r.le
        _ = ((Z * (M : ℝ)) / (d : ℝ)) * Kc * (Real.log D) ^ (-4 / 5 : ℝ) := by
              field_simp [hd_pos_r.ne']
        _ ≤ (Z * (M : ℝ)) * Kc * (Real.log D) ^ (-4 / 5 : ℝ) := by
              have h1d : (Z * (M : ℝ)) / (d : ℝ) ≤ Z * (M : ℝ) :=
                div_le_self (by positivity) (by exact_mod_cast hd)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1d hKc.le) (by positivity)
    have hcard_char : (Finset.univ : Finset (DirichletCharacter ℂ q')).card = q'.totient := by
      simpa using MajorResidueSubdivisionAux.card_dirichletCharacter_eq_totient q'
    have htot_pos : (0 : ℝ) < (q'.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq'
    calc
      ∫ s in Z..(2 * Z), Bsum b s
          ≤ (q'.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ q', ∫ s in Z..(2 * Z), W χ (s / (d : ℝ)) :=
            hmono
      _ ≤ (q'.totient : ℝ)⁻¹ * ∑ _χ : DirichletCharacter ℂ q',
            (Z * (M : ℝ)) * Kc * (Real.log D) ^ (-4 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hsingle_char χ) (by positivity)
      _ = (Z * (M : ℝ)) * Kc * (Real.log D) ^ (-4 / 5 : ℝ) := by
          rw [Finset.sum_const, hcard_char, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ htot_pos.ne', one_mul]
  have hshift_sum (j : ℕ) (hj : j ∈ Finset.range k) (b : ZMod q) :
      ∫ t in Z..(2 * Z), Bsum b (t + ((j * M : ℕ) : ℝ)) ≤
        (Z * (M : ℝ)) * Kc * (Real.log D) ^ (-4 / 5 : ℝ) + (D : ℝ) * (M : ℝ) := by
    have hj_le : ((j * M : ℕ) : ℝ) ≤ (D : ℝ) := by
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hj_k : j * M ≤ k * M := Nat.mul_le_mul_right M hj_lt.le
      exact (Nat.cast_le.mpr (hj_k.trans (Nat.div_mul_le_self D M)))
    have hsh := MajorResidueSubdivisionAux.integral_shift_le (Bsum b) (M : ℝ) (hB_bound b)
      hZ.le (Nat.cast_nonneg _) (hB_int b ((j * M : ℕ) : ℝ) (Nat.cast_nonneg _))
    refine hsh.trans ?_
    exact add_le_add (hB_single b) (mul_le_mul_of_nonneg_right hj_le hM_pos_r.le)
  have hblocks_sum :
      ∑ j ∈ Finset.range k, ∑ b : ZMod q, ∫ t in Z..(2 * Z), Bsum b (t + ((j * M : ℕ) : ℝ)) ≤
        (Z * (D : ℝ)) * ((q : ℝ) * Kc * (Real.log D) ^ (-4 / 5 : ℝ)) +
          (q : ℝ) * (D : ℝ) * (D : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range k, ∑ _b : ZMod q,
            ((Z * (M : ℝ)) * Kc * (Real.log D) ^ (-4 / 5 : ℝ) + (D : ℝ) * (M : ℝ)) :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun b _ => hshift_sum j hj b
      _ = (k : ℝ) * (q : ℝ) * ((Z * (M : ℝ)) * Kc * (Real.log D) ^ (-4 / 5 : ℝ) + (D : ℝ) * (M : ℝ)) := by
          simp [Finset.sum_const, ZMod.card, nsmul_eq_mul, mul_assoc]
          ring
      _ = ((k : ℝ) * (M : ℝ)) * (Z * ((q : ℝ) * Kc * (Real.log D) ^ (-4 / 5 : ℝ)) + (q : ℝ) * (D : ℝ)) := by
          ring
      _ ≤ (D : ℝ) * (Z * ((q : ℝ) * Kc * (Real.log D) ^ (-4 / 5 : ℝ)) + (q : ℝ) * (D : ℝ)) :=
          mul_le_mul_of_nonneg_right hkM (by positivity)
      _ = (Z * (D : ℝ)) * ((q : ℝ) * Kc * (Real.log D) ^ (-4 / 5 : ℝ)) + (q : ℝ) * (D : ℝ) * (D : ℝ) := by
          ring
  have hphase_err :
      Z * ((k : ℝ) * (2 * Real.pi * |α - (r : ℝ)| * (M : ℝ) ^ 2) + (M : ℝ)) ≤
        (Z * (D : ℝ)) * (4 * Real.pi * (Real.log D) ^ (-10 : ℝ) + (Real.log D) ^ (-20 : ℝ)) := by
    have hα_bound : |α - (r : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := hApprox.2
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
    have hqQ : (1 / 2 : ℝ) * ((D : ℝ) * (Real.log D) ^ (-10 : ℝ)) ≤ (q : ℝ) * (Q : ℝ) :=
      hQ_lo.trans (le_mul_of_one_le_left hQ_pos_r.le hq_ge1)
    have hα_est : |α - (r : ℝ)| ≤ 2 / ((D : ℝ) * (Real.log D) ^ (-10 : ℝ)) := by
      refine hα_bound.trans ?_
      rw [one_div, show (2 : ℝ) / ((D : ℝ) * (Real.log D) ^ (-10 : ℝ)) =
        ((1 / 2 : ℝ) * ((D : ℝ) * (Real.log D) ^ (-10 : ℝ)))⁻¹ by ring]
      exact inv_anti₀ (by positivity) hqQ
    have hkM_err :
        (k : ℝ) * (2 * Real.pi * |α - (r : ℝ)| * (M : ℝ) ^ 2) ≤
          4 * Real.pi * (D : ℝ) * (Real.log D) ^ (-10 : ℝ) := by
      calc
        (k : ℝ) * (2 * Real.pi * |α - (r : ℝ)| * (M : ℝ) ^ 2)
            = 2 * Real.pi * ((k : ℝ) * (M : ℝ)) * (M : ℝ) * |α - (r : ℝ)| := by ring
        _ ≤ 2 * Real.pi * (D : ℝ) * ((D : ℝ) * (Real.log D) ^ (-20 : ℝ)) *
              (2 / ((D : ℝ) * (Real.log D) ^ (-10 : ℝ))) := by
            refine mul_le_mul ?_ hα_est (abs_nonneg _) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hkM (by positivity)) hM_le
              hM_pos_r.le (by positivity)
        _ = 4 * Real.pi * (D : ℝ) * ((Real.log D) ^ (-20 : ℝ) / (Real.log D) ^ (-10 : ℝ)) := by
            field_simp [hD_pos_r.ne', hlogD_pos.ne']
            ring
        _ ≤ 4 * Real.pi * (D : ℝ) * (Real.log D) ^ (-10 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.rpow_sub hlogD_pos]
            exact Real.rpow_le_rpow_of_exponent_le hlogD1 (by norm_num)
    calc
      Z * ((k : ℝ) * (2 * Real.pi * |α - (r : ℝ)| * (M : ℝ) ^ 2) + (M : ℝ))
          ≤ Z * (4 * Real.pi * (D : ℝ) * (Real.log D) ^ (-10 : ℝ) +
              (D : ℝ) * (Real.log D) ^ (-20 : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add hkM_err hM_le) hZ.le
      _ = (Z * (D : ℝ)) * (4 * Real.pi * (Real.log D) ^ (-10 : ℝ) + (Real.log D) ^ (-20 : ℝ)) := by
            ring
  have hfinal_int := hint_total.trans (add_le_add hblocks_sum hphase_err)
  have hZD_pos : 0 < Z * (D : ℝ) := mul_pos hZ hD_pos_r
  have hdiv :
      (∫ t in Z..(2 * Z),
          ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + (D : ℝ)⌋₊, c n * MajorResidueSubdivisionAux.phaseAux α n‖) /
          (Z * (D : ℝ)) ≤
        (q : ℝ) * Kc * (Real.log D) ^ (-4 / 5 : ℝ) + (q : ℝ) * ((D : ℝ) / Z) +
          (4 * Real.pi * (Real.log D) ^ (-10 : ℝ) + (Real.log D) ^ (-20 : ℝ)) := by
    rw [div_le_iff₀ hZD_pos]
    refine hfinal_int.trans_eq ?_
    field_simp [hZ.ne', hD_pos_r.ne']
  have hterm1 : (q : ℝ) * Kc * (Real.log D) ^ (-4 / 5 : ℝ) ≤ Kc * (Real.log D) ^ (-1 / 10 : ℝ) := by
    calc
      (q : ℝ) * Kc * (Real.log D) ^ (-4 / 5 : ℝ)
          ≤ Real.sqrt (Real.log D) * Kc * (Real.log D) ^ (-4 / 5 : ℝ) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq_le_sqrt hKc.le)
              (by positivity)
      _ = Kc * ((Real.log D) ^ (1 / 2 : ℝ) * (Real.log D) ^ (-4 / 5 : ℝ)) := by
            rw [Real.sqrt_eq_rpow]
            ring
      _ = Kc * (Real.log D) ^ (-3 / 10 : ℝ) := by
            rw [← Real.rpow_add hlogD_pos]
            congr 2
            norm_num
      _ ≤ Kc * (Real.log D) ^ (-1 / 10 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ hKc.le
            exact Real.rpow_le_rpow_of_exponent_le hlogD1 (by norm_num)
  have hterm2 : (q : ℝ) * ((D : ℝ) / Z) ≤ (Real.log D) ^ (-1 / 10 : ℝ) := by
    have hsqrt_le_log : Real.sqrt (Real.log D) ≤ Real.log D := by
      rw [Real.sqrt_le_left hlogD_pos.le]
      exact le_self_pow₀ hlogD1 (by norm_num)
    have hq_le_log : (q : ℝ) ≤ Real.log D := hq_le_sqrt.trans hsqrt_le_log
    exact (mul_le_mul_of_nonneg_right hq_le_log (by positivity)).trans hDZ_scaled
  have hterm3 : (Real.log D) ^ (-10 : ℝ) ≤ (Real.log D) ^ (-1 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hlogD1 (by norm_num)
  have hterm4 : (Real.log D) ^ (-20 : ℝ) ≤ (Real.log D) ^ (-1 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hlogD1 (by norm_num)
  refine hdiv.trans ?_
  calc
    (q : ℝ) * Kc * (Real.log D) ^ (-4 / 5 : ℝ) + (q : ℝ) * ((D : ℝ) / Z) +
        (4 * Real.pi * (Real.log D) ^ (-10 : ℝ) + (Real.log D) ^ (-20 : ℝ))
        ≤ Kc * (Real.log D) ^ (-1 / 10 : ℝ) + (Real.log D) ^ (-1 / 10 : ℝ) +
            (4 * Real.pi * (Real.log D) ^ (-1 / 10 : ℝ) + (Real.log D) ^ (-1 / 10 : ℝ)) := by
          gcongr
    _ = (Kc + 4 * Real.pi + 2) * (Real.log D) ^ (-1 / 10 : ℝ) := by ring
