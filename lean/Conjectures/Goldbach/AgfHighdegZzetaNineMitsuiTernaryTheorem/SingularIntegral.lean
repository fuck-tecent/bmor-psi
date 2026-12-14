import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Parseval

/- Lower bound for the contribution of the neighborhood of zero. -/
open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K]

/-- Translation by a basis element changes the weight by at most one
over the radius on the union of two translates of the box. -/
theorem uSum_shift_bound (c : ℤ) {X : ℕ} (hX : 0 < X) (t : Fr K) (e : 𝓞 K) (he : ht e = 1) :
    ‖wave t e - 1‖ * ‖uSum c X t‖ ≤ 2 * ((box K c X).card : ℝ) / X := by
  let B := box K c X
  let D := B.image (fun x => x + e)
  let T := B ∪ D
  have hB : B ⊆ T := Finset.subset_union_left
  have hD : D ⊆ T := Finset.subset_union_right
  have H : uSum c X t = ∑ x ∈ B, (bump c X x : ℂ) * wave t x := by
    simp only [uSum, expSum, one_mul, B]
  have H₀ : uSum c X t = ∑ x ∈ T, (bump c X x : ℂ) * wave t x := by
    rw [H]
    refine Finset.sum_subset hB fun x _ hx => ?_
    rw [bump_eq_zero_of_notMem_box hX hx, Complex.ofReal_zero, zero_mul]
  have H₁ : wave t e * uSum c X t = ∑ x ∈ T, (bump c X (x - e) : ℂ) * wave t x := by
    have hs : (∑ x ∈ D, (bump c X (x - e) : ℂ) * wave t x) =
        ∑ x ∈ T, (bump c X (x - e) : ℂ) * wave t x := by
      refine Finset.sum_subset hD fun x _ hx => ?_
      have hn : x - e ∉ B := fun h => hx (Finset.mem_image.mpr ⟨_, h, sub_add_cancel x e⟩)
      rw [bump_eq_zero_of_notMem_box hX hn, Complex.ofReal_zero, zero_mul]
    rw [H, ← hs, Finset.mul_sum]
    unfold D
    rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_sub_cancel_right, wave_add]
    ring
  have ht : (T.card : ℝ) ≤ 2 * (B.card : ℝ) := by
    have hcard : D.card ≤ B.card := Finset.card_image_le
    have hle : T.card ≤ 2 * B.card := by
      have h := Finset.card_union_le B D
      dsimp [T]
      omega
    exact_mod_cast hle
  rw [← norm_mul, sub_mul, one_mul, H₁, H₀, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _ ∈ T, (1 : ℝ) / X := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [← sub_mul, norm_mul, norm_wave, mul_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have h := bump_lipschitz c X (x - e) x
      rwa [show x - e - x = -e by abel, ht_neg, he] at h
    _ = (T.card : ℝ) / X := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ _ := div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)

theorem norm_uSum_le_of_not_near (c : ℤ) {X Q : ℕ} {t : Fr K} (hX : 0 < X)
    (hQ : 0 < Q) (ht : ¬ near Q X t) :
    ‖uSum c X t‖ ≤ 3 ^ deg K * (X : ℝ) ^ deg K / Q := by
  have hX' : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  rw [near, width_le_iff (by positivity)] at ht
  push Not at ht
  obtain ⟨i, hi⟩ := ht
  let e := RingOfIntegers.basis K i
  have he : ht e = 1 := ht_basis i
  have h₁ : (Q : ℝ) / X < ‖t e‖ := hi
  have h₂ := norm_wave_sub_one_ge t e
  have h₃ : 2 * ((Q : ℝ) / X) ≤ ‖wave t e - 1‖ := by
    linarith only [h₁, h₂, norm_nonneg (t e)]
  have h₄ := (mul_le_mul_of_nonneg_right h₃ (norm_nonneg (uSum c X t))).trans
    (uSum_shift_bound c hX t e he)
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hX'] at h₄
  rw [le_div_iff₀ hQ']
  linarith only [h₄, card_box_le_volume K c hX]

theorem uSum_tail_le (c : ℤ) (z : 𝓞 K) {X Q P : ℕ}
    (hX : 0 < X) (hQ : 0 < Q) (hP : 10 * X ≤ P) :
    ‖∑ t ∈ (tors K P).filter (fun t => ¬ near Q X t),
        (uSum c X t) ^ 2 * uSum (-2 * c) X t * wave t (-z)‖ ≤
      (3 ^ deg K) ^ 2 / (Q : ℝ) * (P : ℝ) ^ deg K * ((X : ℝ) ^ deg K) ^ 2 := by
  let T := (tors K P).filter (fun t => ¬ near Q X t)
  let U := 3 ^ deg K * (X : ℝ) ^ deg K / Q
  have hU : 0 ≤ U := by unfold U; positivity
  have hs : (∑ t ∈ T, ‖uSum c X t‖ ^ 2) ≤ 3 ^ deg K * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K := by
    refine le_trans ?_ (uSum_parseval_le hX hP K c)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  calc
    _ ≤ ∑ t ∈ T, ‖uSum c X t‖ ^ 2 * U := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
      rw [norm_mul, norm_wave, mul_one, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (norm_uSum_le_of_not_near _ hX hQ (Finset.mem_filter.mp ht).2) (sq_nonneg _)
    _ = (∑ t ∈ T, ‖uSum c X t‖ ^ 2) * U := (Finset.sum_mul _ _ _).symm
    _ ≤ (3 ^ deg K * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K) * U :=
      mul_le_mul_of_nonneg_right hs hU
    _ = _ := by unfold U; ring

theorem expSum_neg (f : 𝓞 K → ℝ) (c : ℤ) (X : ℕ) (t : Fr K) :
    expSum f c X (-t) = star (expSum f c X t) := by
  simp only [expSum, wave_neg_left, Complex.star_def, map_sum, map_mul, Complex.conj_ofReal]

theorem near_uSum_im_eq_zero (c : ℤ) (z : 𝓞 K) (Q X P : ℕ) :
    (∑ t ∈ (tors K P).filter (near Q X),
      (uSum c X t) ^ 2 * uSum (-2 * c) X t * wave t (-z)).im = 0 := by
  let T := (tors K P).filter (near Q X)
  let F : Fr K → ℂ := fun t => (uSum c X t) ^ 2 * uSum (-2 * c) X t * wave t (-z)
  have hs (t : Fr K) (ht : t ∈ T) : -t ∈ T := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨neg_mem_tors h₁, by simpa only [near, width_neg] using h₂⟩
  have hf : (starRingEnd ℂ) (∑ t ∈ T, F t) = ∑ t ∈ T, F t := by
    rw [map_sum]
    refine Finset.sum_bij' (fun t _ => -t) (fun t _ => -t) hs hs
      (fun t _ => neg_neg t) (fun t _ => neg_neg t) ?_
    intro t _
    simp only [F, uSum, expSum_neg, wave_neg_left, Complex.star_def, map_mul, map_pow]
  have hi := congrArg Complex.im hf
  rw [Complex.conj_im] at hi
  change (∑ t ∈ T, F t).im = 0
  linarith

private theorem bump_half {c : ℤ} {X : ℕ} {x : 𝓞 K} (hX : 0 < X)
    (hx : ht (x - center K c X) ≤ (X : ℝ) / 2) : 1 / 2 ≤ bump c X x := by
  have h : ht (x - center K c X) / X ≤ (1 : ℝ) / 2 :=
    (div_le_iff₀ (Nat.cast_pos.mpr hX)).mpr (by linarith)
  exact (show (1 : ℝ) / 2 ≤ 1 - ht (x - center K c X) / X by linarith).trans (le_max_right _ _)

/-- Restrict the first two coordinates to the translates of cubes of
radius one eighth of X. The third coordinate then has weight at least
one half for X large compared with the fixed target. -/
theorem bump_triple_lower (c : ℤ) (z : 𝓞 K) {X : ℕ} (hX : 0 < X) (hz : 4 * ht z ≤ X) :
    ((X : ℝ) ^ deg K / 8 ^ deg K) ^ 2 / 8 ≤
      ∑ x ∈ box K c X, ∑ y ∈ box K c X,
        bump c X x * bump c X y * bump (-2 * c) X (z - (x + y)) := by
  let I := (cube K (X / 8)).image (fun x => center K c X + x)
  have hrad : ((X / 8 : ℕ) : ℝ) ≤ (X : ℝ) / 8 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    exact_mod_cast (by omega : X / 8 * 8 ≤ X)
  have hmem (x : 𝓞 K) (hx : x ∈ I) : ht (x - center K c X) ≤ (X : ℝ) / 8 := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    rw [add_sub_cancel_left]
    exact (mem_cube.mp hu).trans hrad
  have hsub : I ⊆ box K c X := by
    intro x hx
    exact mem_box.mpr (by linarith [hmem x hx, Nat.cast_nonneg (α := ℝ) X])
  have hcard : (X : ℝ) ^ deg K / 8 ^ deg K ≤ (I.card : ℝ) := by
    unfold I
    rw [Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h), card_cube,
      div_le_iff₀ (by positivity), Nat.cast_pow, ← mul_pow]
    exact_mod_cast Nat.pow_le_pow_left (by omega : X ≤ (2 * (X / 8) + 1) * 8) (deg K)
  let F := fun x y => bump c X x * bump c X y * bump (-2 * c) X (z - (x + y))
  have hf (x y : 𝓞 K) : 0 ≤ F x y :=
    mul_nonneg (mul_nonneg (bump_nonneg _ _ _) (bump_nonneg _ _ _)) (bump_nonneg _ _ _)
  have hw (x : 𝓞 K) (hx : x ∈ I) (y : 𝓞 K) (hy : y ∈ I) : 1 / 8 ≤ F x y := by
    have hxp := hmem x hx
    have hyp := hmem y hy
    have hpos : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    have hxw := bump_half (x := x) (c := c) hX (by linarith only [hxp, hpos])
    have hyw := bump_half (x := y) (c := c) hX (by linarith only [hyp, hpos])
    have he : z - (x + y) - center K (-2 * c) X =
        z - ((x - center K c X) + (y - center K c X)) := by
      linear_combination -center_cancel K c X
    have hww : 1 / 2 ≤ bump (-2 * c) X (z - (x + y)) := by
      apply bump_half hX
      rw [he]
      have hxy := ht_add_le (x - center K c X) (y - center K c X)
      exact (ht_sub_le _ _).trans (by linarith only [hxp, hyp, hz, hxy])
    rw [show (1 : ℝ) / 8 = (1 / 2) * (1 / 2) * (1 / 2) by norm_num]
    exact mul_le_mul (mul_le_mul hxw hyw (by norm_num) (bump_nonneg _ _ _))
      hww (by norm_num) (mul_nonneg (bump_nonneg _ _ _) (bump_nonneg _ _ _))
  calc
    _ ≤ (I.card : ℝ) ^ 2 / 8 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard _) (by norm_num)
    _ = ∑ _ ∈ I, ∑ _ ∈ I, (1 : ℝ) / 8 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ x ∈ I, ∑ y ∈ I, F x y :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hw x hx y hy
    _ ≤ ∑ x ∈ I, ∑ y ∈ box K c X, F x y :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hf x y
    _ ≤ ∑ x ∈ box K c X, ∑ y ∈ box K c X, F x y :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
        Finset.sum_nonneg fun y _ => hf x y

theorem uSum_full_lower (c : ℤ) (z : 𝓞 K) {X P : ℕ} (hX : 0 < X)
    (hz : 4 * ht z ≤ X) (hP : 10 * X ≤ P) :
    (1 / (8 * (8 ^ deg K) ^ 2)) * (P : ℝ) ^ deg K * ((X : ℝ) ^ deg K) ^ 2 ≤
      (∑ t ∈ tors K P, (uSum c X t) ^ 2 * uSum (-2 * c) X t * wave t (-z)).re := by
  unfold uSum
  rw [expSum_triple hX hP _ c z (by linarith [ht_nonneg z]), Complex.ofReal_re]
  simp only [one_mul]
  have h := mul_le_mul_of_nonneg_left (bump_triple_lower c z hX hz)
    (by positivity : 0 ≤ (P : ℝ) ^ deg K)
  exact le_trans (by ring_nf; exact le_rfl) h

theorem near_uSum_lower (c : ℤ) (z : 𝓞 K) (A : ℕ) (hA : 0 < A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      let I := ∑ t ∈ (tors K P).filter (near (scale A X) X),
        (uSum c X t)^2 * uSum (-2*c) X t * wave t (-z)
      δ * (P : ℝ)^deg K * ((X : ℝ)^deg K)^2 ≤ I.re ∧ I.im = 0 := by
  let δ : ℝ := (1 / (8 * (8 ^ deg K) ^ 2)) / 2
  have hδ : 0 < δ := by unfold δ; positivity
  let M : ℝ := (3 ^ deg K) ^ 2 / δ
  have hM : 0 < M := by unfold M; positivity
  refine ⟨δ, hδ, ?_⟩
  have hlog : ∀ᶠ X : ℕ in atTop, M + 1 ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (M + 1))
  filter_upwards [eventually_gt_atTop 0, hlog,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4 * ht z))]
    with X hX hL hz P hP
  refine ⟨?_, near_uSum_im_eq_zero c z _ _ _⟩
  have hQ : M ≤ (scale A X : ℝ) := by
    have h₁ : 1 ≤ Real.log (X : ℝ) := by linarith only [hL, hM]
    have h₂ : Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ A := by
      simpa only [pow_one] using pow_le_pow_right₀ h₁ (show 1 ≤ A from hA)
    have h₃ : Real.log (X : ℝ) ^ A < (scale A X : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hL, h₂, h₃]
  have hQpos : (0 : ℝ) < scale A X := hM.trans_le hQ
  have hsmall : (3 ^ deg K) ^ 2 / (scale A X : ℝ) ≤ δ := by
    rw [div_le_iff₀ hQpos, mul_comm]
    exact (div_le_iff₀ hδ).mp hQ
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ (P : ℝ) ^ deg K))
    (sq_nonneg ((X : ℝ) ^ deg K))
  have htail := (Complex.re_le_norm _).trans
    ((uSum_tail_le c z hX (Nat.cast_pos.mp hQpos) hP).trans hs)
  have hfull := uSum_full_lower c z hX hz hP
  rw [← Finset.sum_filter_add_sum_filter_not _ (near (scale A X) X), Complex.add_re] at hfull
  unfold δ at htail ⊢
  linarith only [htail, hfull]

end CMGoldNine
end
