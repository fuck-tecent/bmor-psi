import Mathlib

/-!
Li and Liu, *Theorem (1+1.9) on the Goldbach Conjecture*, v2, §1.
The offset logarithmic integral here is the oriented integral from 2, as in
the paper. The proof uses it only on compact intervals strictly above 1.
-/

private theorem liLiu_cutoff_lt_two (x : ℝ) (hx : 0 < x) :
    1 + Real.exp (-(x ^ 2)) < 2 := by
  have he := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sq_pos_of_pos hx))
  linarith

private theorem liLiu_offset_lower (x : ℝ) (hx : 0 < x) :
    x ^ 2 ≤ -(∫ t in (2 : ℝ)..(1 + Real.exp (-(x ^ 2))), (Real.log t)⁻¹) := by
  let u := 1 + Real.exp (-(x ^ 2))
  have hu : 1 < u := by dsimp [u]; linarith [Real.exp_pos (-(x ^ 2))]
  have hu' : u < 2 := liLiu_cutoff_lt_two x hx
  have hpoint (t : ℝ) (ht : t ∈ Set.uIcc u 2) : 1 < t := by
    rw [Set.uIcc_of_le hu'.le] at ht
    exact hu.trans_le ht.1
  have hshift : IntervalIntegrable (fun t : ℝ => (t - 1)⁻¹) MeasureTheory.volume u 2 :=
    ((continuous_id.sub continuous_const).continuousOn.inv₀
      (fun t ht => ne_of_gt (sub_pos.mpr (hpoint t ht)))).intervalIntegrable
  have hlog : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) MeasureTheory.volume u 2 :=
    (((continuous_id.continuousOn.log fun t ht => ne_of_gt (lt_trans zero_lt_one (hpoint t ht)))).inv₀
      (fun t ht => (Real.log_pos (hpoint t ht)).ne')).intervalIntegrable
  have hcompare := intervalIntegral.integral_mono_on hu'.le hshift hlog
    (fun t ht => inv_anti₀ (Real.log_pos (hu.trans_le ht.1))
      (Real.log_le_sub_one_of_pos (lt_trans zero_lt_one (hu.trans_le ht.1))))
  have hprimitive : (∫ t in u..(2 : ℝ), (t - 1)⁻¹) = x ^ 2 := by
    rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t⁻¹) 1,
      integral_inv_of_pos (sub_pos.mpr hu) (by norm_num)]
    simp [u, show (2 : ℝ) - 1 = 1 by norm_num, one_div]
  rw [show 1 + Real.exp (-(x ^ 2)) = u from rfl, intervalIntegral.integral_symm]
  linarith

theorem Conjectures.Goldbach.LiLiuWehPositiveCutoff :
    (by
      classical
      let err (q a m : ℕ) (t : ℝ) : ℝ :=
        (((Finset.Icc 2 ⌊t⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (m * p) % q = a % q)).card : ℝ) -
          (∫ u in (2 : ℝ)..t, (Real.log u)⁻¹) / (q.totient : ℝ)
      let estimate (α A B C X : ℝ) (f : ℕ → ℝ) (cut : ℝ → ℝ → ℕ → ℝ) : Prop :=
        ∀ x ≥ X, ∀ (y : ℕ → ℝ) (a : ℕ → ℕ),
          (∀ q, 0 < y q ∧ y q ≤ x ∧ (a q).Coprime q) →
          (∑ q ∈ Finset.Icc 1 ⌊x ^ (999 / 1000 : ℝ) / (Real.log x) ^ B⌋₊,
            |∑ m ∈ (Finset.Icc 1 ⌊x ^ (1 - α)⌋₊).filter (fun m : ℕ => m.Coprime q),
              f m * err q (a q) m (cut x (y q) m)|) ≤ C * x / (Real.log x) ^ A
      exact ¬ (∀ α : ℝ, 0 < α → α ≤ 1 → ∀ f : ℕ → ℝ,
        (∃ F : ℝ, ∀ m : ℕ, 0 < m → |f m| ≤ F) →
        ∀ (r₁ : ℝ → ℝ → ℝ) (r₂ : ℝ → ℝ → ℕ → ℝ),
        (∀ x ≥ (2 : ℝ), ∀ y : ℝ, 0 < y → y ≤ x →
          0 < r₁ x y ∧ ∀ m : ℕ, 0 < m → 0 < r₂ x y m) →
        (∃ K > (0 : ℝ), ∃ X₀ ≥ (2 : ℝ), ∀ x ≥ X₀, ∀ y : ℝ, 0 < y → y ≤ x →
          r₁ x y ≤ K * x ^ α ∧
          ∀ m : ℕ, 0 < m → (m : ℝ) ≤ x ^ α → (m : ℝ) * r₂ x y m ≤ K * x) →
        ∀ A > (0 : ℝ), ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∃ X ≥ (2 : ℝ),
          estimate α A B C X f (fun _ y m => y / (m : ℝ)) ∧
          estimate α A B C X f (fun x y _ => r₁ x y) ∧
          estimate α A B C X f r₂)) := by
  classical
  intro err estimate weh
  let cutoff (x : ℝ) := 1 + Real.exp (-(x ^ 2))
  have hpos (x : ℝ) : 0 < cutoff x := by dsimp [cutoff]; positivity
  have hsmall (x : ℝ) (hx : 0 < x) : cutoff x < 2 := liLiu_cutoff_lt_two x hx
  obtain ⟨B, _, C, hC, X, _, _, second, _⟩ :=
    weh 1 zero_lt_one le_rfl (fun _ => 1) ⟨1, by simp⟩
      (fun x _ => cutoff x) (fun _ _ _ => 2)
      (by intro x _ y _ _; exact ⟨hpos x, by simp⟩)
      ⟨2, by norm_num, 2, le_rfl, by
        intro x hx y _ _
        simp only [Real.rpow_one]
        constructor
        · linarith [hsmall x (by linarith)]
        · intro m _ hm
          linarith⟩
      1 zero_lt_one
  have hgrowth := (isLittleO_log_rpow_rpow_atTop B
    (show 0 < (999 / 1000 : ℝ) by norm_num)).bound zero_lt_one
  obtain ⟨x, hX, hxC, hx2, hlog, hg⟩ :=
    ((Filter.eventually_ge_atTop X).and ((Filter.eventually_gt_atTop C).and
      ((Filter.eventually_gt_atTop (2 : ℝ)).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and hgrowth)))).exists
  have hx : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := by linarith
  have hQ : 1 ≤ ⌊x ^ (999 / 1000 : ℝ) / (Real.log x) ^ B⌋₊ := by
    apply (Nat.one_le_floor_iff _).mpr
    apply (one_le_div (Real.rpow_pos_of_pos hlogpos B)).mpr
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le _),
      abs_of_nonneg (Real.rpow_nonneg hlogpos.le _)] using hg
  have hprimes : Finset.Icc 2 ⌊cutoff x⌋₊ = ∅ := by
    apply Finset.Icc_eq_empty_of_lt
    exact (Nat.floor_lt (hpos x).le).mpr (by simpa using hsmall x hx)
  have hbound := second x hX (fun _ => x) (fun _ => 1)
    (fun _ => ⟨hx, le_rfl, Nat.coprime_one_left _⟩)
  simp only [err, sub_self, Real.rpow_zero, Nat.floor_one, Finset.Icc_self,
    one_mul, hprimes, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
    zero_sub, Real.rpow_one] at hbound
  have habs : |∫ t in (2 : ℝ)..cutoff x, (Real.log t)⁻¹| ≤ C * x / Real.log x := by
    refine le_trans ?_ hbound
    refine le_trans ?_ (Finset.single_le_sum
      (a := (1 : ℕ)) (fun q _ => abs_nonneg _) (Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩))
    simp
  have hquadratic := (liLiu_offset_lower x hx).trans (neg_le_abs _)
  have hlinear := div_le_self (show 0 ≤ C * x by positivity) hlog
  have hcontr : x ^ 2 ≤ C * x := hquadratic.trans (habs.trans hlinear)
  nlinarith [mul_pos (sub_pos.mpr hxC) hx]
