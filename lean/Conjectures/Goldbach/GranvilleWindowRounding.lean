import Mathlib

open MeasureTheory Finset

private theorem closed_range_198 (a b : ℕ) :
    Icc a b = Ico a (b + 1) := by
  ext n
  simp only [mem_Icc, mem_Ico]
  omega

private theorem rounded_198 (X : ℝ) (hX : 1 ≤ X)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    |(∫ x in X..2*X, f ⌊x⌋₊) - ∑ n ∈ Icc ⌈X⌉₊ ⌊2*X⌋₊, f n| ≤ 2 := by
  let a := ⌈X⌉₊
  let b := ⌊2*X⌋₊ + 1
  have ha : X ≤ (a : ℝ) := Nat.le_ceil _
  have ha' : (a : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hb : 2 * X < (b : ℝ) := by
    dsimp [b]
    push_cast
    exact Nat.lt_floor_add_one _
  have hb' : (b : ℝ) ≤ 2*X + 1 := by
    dsimp [b]
    push_cast
    exact add_le_add_left (Nat.floor_le (by linarith)) _
  have hab : a ≤ b := by exact_mod_cast (show (a : ℝ) ≤ b by linarith)
  let g : ℝ → ℝ := fun x => f ⌊x⌋₊
  have hg (x : ℝ) : ‖g x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf ⌊x⌋₊).1]
    exact (hf _).2
  have hi (u v : ℝ) : IntervalIntegrable g volume u v := by
    have hm : Measurable g :=
      (measurable_of_countable f).comp (measurable_id.nat_floor)
    rw [intervalIntegrable_iff]
    apply IntegrableOn.of_bound _ hm.aestronglyMeasurable 1
    · exact Filter.Eventually.of_forall hg
    · exact measure_Ioc_lt_top
  have heq : (∫ x in (a : ℝ)..(b : ℝ), g x) =
      ∑ n ∈ Icc ⌈X⌉₊ ⌊2*X⌋₊, f n := by
    rw [closed_range_198, ← intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a := fun n => (n : ℝ)) hab (fun _ _ => hi _ _)]
    apply sum_congr rfl
    intro i _
    push_cast
    calc
      _ = ∫ _x in (i : ℝ)..(i : ℝ)+1, f i := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [volume.ae_ne ((i : ℝ)+1)] with x hne hx
        rw [Set.uIoc_of_le (by linarith : (i : ℝ) ≤ i+1)] at hx
        have hx0 := le_trans (Nat.cast_nonneg i) hx.1.le
        dsimp [g]
        rw [(Nat.floor_eq_iff hx0).mpr ⟨hx.1.le, lt_of_le_of_ne hx.2 hne⟩]
      _ = f i := by simp [intervalIntegral.integral_const]
  have hbnd (u v : ℝ) : |∫ x in u..v, g x| ≤ |v-u| := by
    simpa only [Real.norm_eq_abs, one_mul] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := u) (b := v) (fun x _ => hg x))
  have h1 := hbnd X a
  have h2 := hbnd (2*X) b
  rw [abs_of_nonneg (sub_nonneg.mpr ha)] at h1
  rw [abs_of_nonneg (sub_nonneg.mpr hb.le)] at h2
  rw [← heq]
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hi X a) (hi a b)
  have h4 := intervalIntegral.integral_add_adjacent_intervals (hi X (2*X)) (hi (2*X) b)
  change |(∫ x in X..2*X, g x) - (∫ x in (a : ℝ)..(b : ℝ), g x)| ≤ 2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

private theorem shift_198 (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1)
    (a b : ℕ) (hab : a ≤ b+1) (i : ℕ) :
    |(∑ n ∈ Icc a b, f (n+i)) - ∑ n ∈ Icc a b, f n| ≤ (i : ℝ) := by
  have hs (u : ℕ) :
      0 ≤ ∑ n ∈ Ico u (u+i), f n ∧ (∑ n ∈ Ico u (u+i), f n) ≤ (i : ℝ) := by
    constructor
    · exact sum_nonneg (fun n _ => (hf n).1)
    · calc
        _ ≤ ∑ _n ∈ Ico u (u+i), (1 : ℝ) := sum_le_sum (fun n _ => (hf n).2)
        _ = _ := by simp
  have ha := hs a
  have hb := hs (b+1)
  rw [closed_range_198, sum_Ico_add', sum_Ico_eq_sub f (by omega : a+i ≤ b+1+i),
      sum_Ico_eq_sub f hab, abs_le]
  rw [sum_Ico_eq_sub f (by omega : a ≤ a+i)] at ha
  rw [sum_Ico_eq_sub f (by omega : b+1 ≤ b+1+i)] at hb
  constructor <;> linarith


theorem Conjectures.Goldbach.GranvilleWindowRounding : (by
  classical
  exact ∀ (X : ℝ) (H : ℕ) (F : ℕ → ℝ),
    10 ≤ H → (H : ℝ) ≤ X → (∀ n : ℕ, 0 ≤ F n ∧ F n ≤ 1) →
    let A : ℕ → ℝ := fun n => (1 / (H : ℝ)) *
      Finset.sum (Finset.Icc 1 H) (fun i => F (n + i))
    let D : ℝ := (1 / X) * Finset.sum (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊) F
    let C : ℝ → ℝ := fun z => (1 / (H : ℝ)) *
      Finset.sum (Finset.Icc (max 1 ⌈z⌉₊) ⌊z + (H : ℝ)⌋₊) F
    (∀ᵐ z ∂(MeasureTheory.volume.restrict (Set.Icc X (2 * X))), C z = A ⌊z⌋₊) ∧
    |(1 / X) * intervalIntegral (fun z : ℝ => A ⌊z⌋₊)
        X (2 * X) MeasureTheory.volume - D| ≤ ((H : ℝ) + 5) / (2 * X) ∧
    (∀ d : ℝ, 0 ≤ d → d ≤ 1 →
      |(1 / X) * intervalIntegral (fun z : ℝ => (A ⌊z⌋₊ - d) ^ 2)
          X (2 * X) MeasureTheory.volume -
        (1 / X) * Finset.sum (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊)
          (fun n => (A n - d) ^ 2)| ≤ 2 / X)) := by
  intro X H F hH hX hF
  intro A D C
  have hh : (10 : ℝ) ≤ H := by exact_mod_cast hH
  have hp : (0 : ℝ) < H := by linarith
  have hx : 0 < X := by linarith
  have hx' : 1 ≤ X := by linarith
  have hc : (Icc 1 H).card = H := by simp
  have hav (n : ℕ) : 0 ≤ A n ∧ A n ≤ 1 := by
    dsimp [A]
    constructor
    · exact mul_nonneg (by positivity) (sum_nonneg (fun i _ => (hF _).1))
    · calc
        _ ≤ 1 / (H : ℝ) * ∑ _i ∈ Icc 1 H, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hF _).2) (by positivity)
        _ = 1 := by simp [hc, hp.ne']
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc,
        (Set.countable_range (fun n : ℕ => (n : ℝ))).ae_notMem
          (volume.restrict (Set.Icc X (2*X)))] with z hz hne
    have hz0 := hx.le.trans hz.1
    have hz' : (⌊z⌋₊ : ℝ) < z := lt_of_le_of_ne (Nat.floor_le hz0)
      (fun he => hne ⟨⌊z⌋₊, he⟩)
    have hceil : ⌈z⌉₊ = ⌊z⌋₊ + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      exact ⟨hz', (Nat.lt_floor_add_one _).le⟩
    dsimp [C, A]
    rw [hceil, max_eq_right (by omega : 1 ≤ ⌊z⌋₊ + 1), Nat.floor_add_natCast hz0,
      closed_range_198, closed_range_198, sum_Ico_add]
    congr 3 <;> omega
  · let I := Icc ⌈X⌉₊ ⌊2*X⌋₊
    have hi : ⌈X⌉₊ ≤ ⌊2*X⌋₊ + 1 := by
      have hh' : (⌈X⌉₊ : ℝ) ≤ (↑(⌊2*X⌋₊+1) : ℝ) := by
        push_cast
        linarith [Nat.ceil_lt_add_one hx.le, Nat.lt_floor_add_one (2*X)]
      exact_mod_cast hh'
    have htri : (∑ i ∈ Icc 1 H, (i : ℝ)) * 2 = (H : ℝ) * (H + 1) := by
      have hnat : (∑ i ∈ Icc 1 H, i) * 2 = H * (H+1) := by
        have hr := sum_range_add_sum_Ico (fun i : ℕ => i) (by omega : 1 ≤ H+1)
        simp only [sum_range_one, zero_add] at hr
        rw [closed_range_198, hr, sum_range_id_mul_two, Nat.add_sub_cancel, Nat.mul_comm]
      have hv := congrArg (fun n : ℕ => (n : ℝ)) hnat
      push_cast at hv
      exact hv
    have hdiff :
        (H : ℝ) * ((∑ n ∈ I, A n) - ∑ n ∈ I, F n) =
          ∑ i ∈ Icc 1 H, ((∑ n ∈ I, F (n+i)) - ∑ n ∈ I, F n) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hc, mul_sub]
      congr 1
      dsimp [A]
      rw [← mul_sum, ← mul_assoc, mul_one_div, div_self hp.ne', one_mul, sum_comm]
    have hdiff' : |(∑ n ∈ I, A n) - ∑ n ∈ I, F n| ≤ ((H : ℝ)+1)/2 := by
      apply le_of_mul_le_mul_left _ hp
      conv_lhs => lhs; rw [← abs_of_pos hp]
      rw [← abs_mul, hdiff]
      calc
        _ ≤ _ := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Icc 1 H, (i : ℝ) := sum_le_sum fun i _ => shift_198 F hF _ _ hi i
        _ = _ := by linarith
    have hwhole : |(∫ z in X..2*X, A ⌊z⌋₊) - ∑ n ∈ I, F n| ≤ ((H : ℝ)+5)/2 := by
      have h := rounded_198 X hx' A hav
      exact (abs_sub_le _ (∑ n ∈ I, A n) _).trans ((add_le_add h hdiff').trans (by linarith))
    dsimp [D]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1/X)]
    exact (mul_le_mul_of_nonneg_left hwhole (by positivity : 0 ≤ 1/X)).trans (by
      apply le_of_eq
      ring)
  · intro d hd hd'
    have hB (n : ℕ) : 0 ≤ (A n - d)^2 ∧ (A n - d)^2 ≤ 1 := by
      constructor
      · exact sq_nonneg _
      · nlinarith [hav n, mul_nonneg (show 0 ≤ 1 - (A n - d) by linarith [hav n])
            (show 0 ≤ 1 + (A n - d) by linarith [hav n])]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1/X)]
    exact (mul_le_mul_of_nonneg_left (rounded_198 X hx' (fun n => (A n - d)^2) hB) (by positivity : 0 ≤ 1/X)).trans
      (by apply le_of_eq; ring)
