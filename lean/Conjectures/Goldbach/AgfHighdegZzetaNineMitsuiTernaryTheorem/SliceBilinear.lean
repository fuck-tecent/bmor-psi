import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SliceCorrelation

/- Weighted Cauchy and a row sum bound for the correlation matrix. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGoldNine.Slice

section Finite

variable {α β : Type}

/-- Expand the weighted second moment, retaining cancellation in the first
variable before taking absolute values. -/
private lemma expand_moment (S : Finset α) (T : Finset β) (w : α → ℝ)
    (b : β → ℂ) (f : α → β → ℂ) :
    ((∑ m ∈ S, w m * ‖∑ y ∈ T, b y * f m y‖ ^ 2 : ℝ) : ℂ) =
      ∑ y ∈ T, ∑ z ∈ T, b y * star (b z) *
        ∑ m ∈ S, (w m : ℂ) * f m y * star (f m z) := by
  have he (m : α) : ((w m * ‖∑ y ∈ T, b y * f m y‖ ^ 2 : ℝ) : ℂ) =
      ∑ y ∈ T, ∑ z ∈ T, b y * star (b z) * ((w m : ℂ) * f m y * star (f m z)) := by
    rw [Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj, map_sum,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, Complex.star_def]
    ring
  rw [Complex.ofReal_sum, Finset.sum_congr rfl (fun m _ => he m), Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm

private lemma schur_rows (T : Finset β) (b : β → ℂ) (G : β → β → ℝ)
    (hG : ∀ y z, 0 ≤ G y z) (hsym : ∀ y z, G y z = G z y)
    {R : ℝ} (hrow : ∀ y ∈ T, ∑ z ∈ T, G y z ≤ R) :
    ∑ y ∈ T, ∑ z ∈ T, ‖b y‖ * ‖b z‖ * G y z ≤ (∑ y ∈ T, ‖b y‖ ^ 2) * R := by
  have h1 : ∑ y ∈ T, ∑ z ∈ T, ‖b y‖ ^ 2 * G y z ≤ (∑ y ∈ T, ‖b y‖ ^ 2) * R := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow y hy) (by positivity)
  have h2 : ∑ y ∈ T, ∑ z ∈ T, ‖b z‖ ^ 2 * G y z =
      ∑ y ∈ T, ∑ z ∈ T, ‖b y‖ ^ 2 * G y z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [hsym]
  have h3 : 2 * (∑ y ∈ T, ∑ z ∈ T, ‖b y‖ * ‖b z‖ * G y z) ≤
      (∑ y ∈ T, ∑ z ∈ T, ‖b y‖ ^ 2 * G y z) + ∑ y ∈ T, ∑ z ∈ T, ‖b z‖ ^ 2 * G y z := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
    linarith only [mul_nonneg (sq_nonneg (‖b y‖ - ‖b z‖)) (hG y z)]
  linarith only [h1, h2, h3]

private lemma moment_le (S : Finset α) (T : Finset β) (w : α → ℝ) (b : β → ℂ)
    (f : α → β → ℂ) (G : β → β → ℝ) (hG : ∀ y z, 0 ≤ G y z)
    (hsym : ∀ y z, G y z = G z y)
    (hcorr : ∀ y ∈ T, ∀ z ∈ T, ‖∑ m ∈ S, (w m : ℂ) * f m y * star (f m z)‖ ≤ G y z)
    {R : ℝ} (hrow : ∀ y ∈ T, ∑ z ∈ T, G y z ≤ R) :
    ∑ m ∈ S, w m * ‖∑ y ∈ T, b y * f m y‖ ^ 2 ≤ (∑ y ∈ T, ‖b y‖ ^ 2) * R := by
  have h := Complex.re_le_norm ((∑ m ∈ S, w m * ‖∑ y ∈ T, b y * f m y‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_re, expand_moment] at h
  refine h.trans (le_trans ?_ (schur_rows T b G hG hsym hrow))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  rw [norm_mul, norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left (hcorr y hy z hz) (by positivity)

end Finite

variable {K : Type} [Field K] [NumberField K]

/-- The smooth enlarged cutoff dominates half of the original indicator. -/
private lemma expand_cutoff {M : ℕ} (hM : 1 ≤ M) (g : 𝓞 K → ℂ) :
    ∑ m ∈ cube K M, ‖g m‖ ^ 2 ≤
      2 * ∑ m ∈ cube K (4 * M), bump 0 (2 * M) m * ‖g m‖ ^ 2 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hsub : cube K M ⊆ cube K (4 * M) := by
    intro x hx
    exact mem_cube.mpr ((mem_cube.mp hx).trans (by push_cast; linarith))
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun m _ _ => mul_nonneg (by norm_num) (mul_nonneg (bump_nonneg _ _ _) (sq_nonneg _))))
  refine Finset.sum_le_sum fun m hm => ?_
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (sq_nonneg _)
  have h : ht m / (2 * (M : ℝ)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mem_cube.mp hm]
  simp only [bump, center, Int.cast_zero, zero_mul, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [h, le_max_right 0 (1 - ht m / (2 * (M : ℝ)))]

/-- Bilinear estimate in terms of a uniform row sum of exceptional weights. -/
theorem bilinear_sq {X M C Y : ℕ} {P R : ℝ} (hX : 0 < X) (hM : 1 ≤ M)
    (hht : ht (1 : 𝓞 K) ≤ M) (hlen : M * Y ≤ C * X) (hP : 1 ≤ P)
    (c : ℤ) (t : Fr K) (a b : 𝓞 K → ℂ)
    (hrow : ∀ y ∈ cube K Y, ∑ z ∈ cube K Y, loss t M P (y - z) ≤ R) :
    ‖∑ m ∈ cube K M, ∑ y ∈ cube K Y,
      a m * b y * (bump c X (m * y) : ℂ) * wave t (m * y)‖ ^ 2 ≤
      (∑ m ∈ cube K M, ‖a m‖ ^ 2) *
        (2 * ((∑ y ∈ cube K Y, ‖b y‖ ^ 2) * (corrConst K C * (M : ℝ) ^ deg K * R))) := by
  let g (m : 𝓞 K) := ∑ y ∈ cube K Y, b y * kernel c X t m y
  let G (y z : 𝓞 K) := corrConst K C * (M : ℝ) ^ deg K * loss t M P (y - z)
  have hscale : 0 ≤ corrConst K C * (M : ℝ) ^ deg K :=
    mul_nonneg (corrConst_pos K C).le (by positivity)
  have hG (y z : 𝓞 K) : 0 ≤ G y z := mul_nonneg hscale (loss_nonneg _ _ hP _)
  have hsym (y z : 𝓞 K) : G y z = G z y := by
    unfold G
    rw [← neg_sub (z) (y), loss_neg]
  have hGsum (y : 𝓞 K) (hy : y ∈ cube K Y) :
      ∑ z ∈ cube K Y, G y z ≤ corrConst K C * (M : ℝ) ^ deg K * R := by
    unfold G
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow y hy) hscale
  have hmoment := moment_le (cube K (4 * M)) (cube K Y) (bump 0 (2 * M)) b
    (kernel c X t) G hG hsym
    (fun _ hy _ hz => correlation_bound hX hM hht hlen hP c t hy hz) hGsum
  have he (m : 𝓞 K) : ∑ y ∈ cube K Y,
      a m * b y * (bump c X (m * y) : ℂ) * wave t (m * y) = a m * g m := by
    unfold g
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold kernel
    ring
  rw [Finset.sum_congr rfl (fun m _ => he m)]
  calc
    _ ≤ (∑ m ∈ cube K M, ‖a m‖ * ‖g m‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_mul] using norm_sum_le (cube K M) (fun m => a m * g m)
    _ ≤ (∑ m ∈ cube K M, ‖a m‖ ^ 2) * ∑ m ∈ cube K M, ‖g m‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((expand_cutoff hM g).trans (mul_le_mul_of_nonneg_left hmoment (by norm_num))) (by positivity)

end CMGoldNine.Slice
end
