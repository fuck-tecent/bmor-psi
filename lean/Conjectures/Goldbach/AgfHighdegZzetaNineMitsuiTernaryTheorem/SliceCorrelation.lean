import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SliceSpacing

/- A first difference over a smooth enlargement of the summation cube. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGoldNine.Slice

variable {K : Type} [Field K] [NumberField K]

/-- Translation by the ring element one does not change a sum supported
in the smaller cube. -/
private lemma shift_sum_one {M : ℕ} (hht : ht (1 : 𝓞 K) ≤ M) (f : 𝓞 K → ℂ)
    (hs : ∀ m, f m ≠ 0 → ht m ≤ 2 * (M : ℝ)) :
    ∑ m ∈ cube K (4 * M), f (m + 1) = ∑ m ∈ cube K (4 * M), f m := by
  refine Finset.sum_bij_ne_zero (fun m _ _ => m + 1) ?_ ?_ ?_ (fun _ _ _ => rfl)
  · intro m _ hm
    apply mem_cube.mpr
    push_cast
    linarith [hs _ hm, Nat.cast_nonneg (α := ℝ) M]
  · intro m _ _ n _ _ h
    exact add_right_cancel h
  · intro m _ hm
    have hmem : m - 1 ∈ cube K (4 * M) := by
      apply mem_cube.mpr
      push_cast
      linarith [hs m hm, ht_sub_le m 1, Nat.cast_nonneg (α := ℝ) M]
    exact ⟨m - 1, hmem, by simpa using hm, sub_add_cancel _ _⟩

private lemma first_difference {M : ℕ} {A : ℝ} (hht : ht (1 : 𝓞 K) ≤ M)
    (u : Fr K) (f : 𝓞 K → ℝ) (hs : ∀ m, f m ≠ 0 → ht m ≤ 2 * (M : ℝ))
    (hd : ∀ m, |f m - f (m + 1)| ≤ A / M) :
    ‖∑ m ∈ cube K (4 * M), (f m : ℂ) * wave u m‖ * ‖u 1‖ ≤
      ((cube K (4 * M)).card : ℝ) * (A / M) := by
  have hsh := shift_sum_one hht (fun m => (f m : ℂ) * wave u m)
    (fun m hm => hs m (fun h => hm (by simp [h])))
  have he : (∑ m ∈ cube K (4 * M), (f m : ℂ) * wave u m) * (wave u 1 - 1) =
      ∑ m ∈ cube K (4 * M), ((f m - f (m + 1) : ℝ) : ℂ) * wave u (m + 1) := by
    rw [mul_sub, mul_one, Finset.sum_mul, ← hsh, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [wave_add, Complex.ofReal_sub]
    ring
  have hn : ‖u 1‖ ≤ ‖wave u 1 - 1‖ := by
    linarith only [norm_wave_sub_one_ge u 1, norm_nonneg (u 1)]
  calc
    _ ≤ ‖∑ m ∈ cube K (4 * M), (f m : ℂ) * wave u m‖ * ‖wave u 1 - 1‖ :=
      mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = ‖∑ m ∈ cube K (4 * M), ((f m - f (m + 1) : ℝ) : ℂ) * wave u (m + 1)‖ :=
      by rw [← norm_mul, he]
    _ ≤ ∑ _m ∈ cube K (4 * M), A / M := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hd m
    _ = _ := by simp

private lemma weighted_loss {M : ℕ} {A P : ℝ} (hht : ht (1 : 𝓞 K) ≤ M)
    (hM : 1 ≤ M) (hA : 1 ≤ A) (hP : 1 ≤ P) (u : Fr K) (f : 𝓞 K → ℝ)
    (hf : ∀ m, |f m| ≤ 1) (hs : ∀ m, f m ≠ 0 → ht m ≤ 2 * (M : ℝ))
    (hd : ∀ m, |f m - f (m + 1)| ≤ A / M) :
    ‖∑ m ∈ cube K (4 * M), (f m : ℂ) * wave u m‖ ≤
      (A * 9 ^ deg K) * (M : ℝ) ^ deg K * loss u M P 1 := by
  have hP0 : 0 < P := by linarith
  have hA0 : 0 < A := by linarith
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hcard := card_cube_le_four K hM (le_refl (4 * M))
  unfold loss
  split
  · rw [mul_one]
    calc
      _ ≤ ∑ _m ∈ cube K (4 * M), (1 : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact hf m
      _ = ((cube K (4 * M)).card : ℝ) := by simp
      _ ≤ (9 : ℝ) ^ deg K * (M : ℝ) ^ deg K := hcard
      _ ≤ A * (9 ^ deg K * (M : ℝ) ^ deg K) := le_mul_of_one_le_left (by positivity) hA
      _ = _ := by ring
  · next h =>
    have hlt : P / M < ‖u 1‖ := lt_of_not_ge h
    calc
      _ ≤ ((cube K (4 * M)).card : ℝ) * (A / M) / (P / M) :=
        (le_div_iff₀ (by positivity)).mpr
          ((mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)).trans (first_difference hht u f hs hd))
      _ = A * ((cube K (4 * M)).card : ℝ) * (1 / P) := by field_simp
      _ ≤ A * (9 ^ deg K * (M : ℝ) ^ deg K) * (1 / P) := by gcongr
      _ = _ := by ring

private lemma product_diff {a b x y : ℝ} (ha : |a| ≤ 1) (hy : |y| ≤ 1) :
    |a * x - b * y| ≤ |x - y| + |a - b| := by
  rw [show a * x - b * y = a * (x - y) + (a - b) * y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha)
    (mul_le_of_le_one_right (abs_nonneg _) hy)

private lemma bump_bound (c : ℤ) (X : ℕ) (x : 𝓞 K) : |bump c X x| ≤ 1 := by
  rw [abs_of_nonneg (bump_nonneg _ _ _)]
  exact bump_le_one _ _ _

private lemma step_bound {X M C Y : ℕ} (hX : 0 < X) (hM : 1 ≤ M)
    (hlen : M * Y ≤ C * X) (c : ℤ) (m : 𝓞 K) {y : 𝓞 K} (hy : y ∈ cube K Y) :
    |bump c X (m * y) - bump c X ((m + 1) * y)| ≤ (C : ℝ) / M := by
  refine (bump_lipschitz _ _ _ _).trans ?_
  rw [show m * y - (m + 1) * y = -y by ring, ht_neg,
    div_le_div_iff₀ (by exact_mod_cast hX) (by exact_mod_cast hM), mul_comm]
  exact (mul_le_mul_of_nonneg_left (mem_cube.mp hy) (Nat.cast_nonneg _)).trans
    (by exact_mod_cast hlen)

/-- Kernel before taking the correlation in the first summation variable. -/
def kernel (c : ℤ) (X : ℕ) (t : Fr K) (m y : 𝓞 K) : ℂ :=
  (bump c X (m * y) : ℂ) * wave t (m * y)

def corrConst (K : Type) [Field K] [NumberField K] (C : ℕ) : ℝ :=
  (1 + ht (1 : 𝓞 K) + 2 * C) * 9 ^ deg K

theorem corrConst_pos (K : Type) [Field K] [NumberField K] (C : ℕ) :
    0 < corrConst K C := by
  unfold corrConst
  have h := ht_nonneg (1 : 𝓞 K)
  positivity

/-- The outer cutoff makes the contribution of the boundary a first difference
of the same size as those of the two original weights. -/
theorem correlation_bound {X M C Y : ℕ} {P : ℝ} (hX : 0 < X) (hM : 1 ≤ M)
    (hht : ht (1 : 𝓞 K) ≤ M) (hlen : M * Y ≤ C * X) (hP : 1 ≤ P)
    (c : ℤ) (t : Fr K) {y z : 𝓞 K} (hy : y ∈ cube K Y) (hz : z ∈ cube K Y) :
    ‖∑ m ∈ cube K (4 * M), (bump 0 (2 * M) m : ℂ) *
      kernel c X t m y * star (kernel c X t m z)‖ ≤
      corrConst K C * (M : ℝ) ^ deg K * loss t M P (y - z) := by
  let f (m : 𝓞 K) := bump 0 (2 * M) m * (bump c X (m * y) * bump c X (m * z))
  have h1 (m : 𝓞 K) : |bump c X (m * y) * bump c X (m * z)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (bump_bound _ _ _)).trans (bump_bound _ _ _)
  have hf (m : 𝓞 K) : |f m| ≤ 1 := by
    rw [show f m = _ from rfl, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (bump_bound _ _ _)).trans (h1 m)
  have hs (m : 𝓞 K) (hm : f m ≠ 0) : ht m ≤ 2 * (M : ℝ) := by
    have hmem : m ∈ box K 0 (2 * M) := by
      by_contra h
      exact hm (by simp [f, bump_eq_zero_of_notMem_box (by omega : 0 < 2 * M) h])
    simpa [center] using mem_box.mp hmem
  have hd (m : 𝓞 K) : |f m - f (m + 1)| ≤ (1 + ht (1 : 𝓞 K) + 2 * C) / M := by
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have h0 := bump_lipschitz 0 (2 * M) m (m + 1)
    rw [show m - (m + 1) = -1 by ring, ht_neg, Nat.cast_mul, Nat.cast_ofNat] at h0
    refine (product_diff (bump_bound _ _ _) (h1 (m + 1))).trans ?_
    have h2 := product_diff (a := bump c X (m * y)) (b := bump c X ((m+1) * y))
      (x := bump c X (m * z)) (y := bump c X ((m+1) * z)) (bump_bound _ _ _) (bump_bound _ _ _)
    have h3 := h2.trans (add_le_add (step_bound hX hM hlen c m hz)
      (step_bound hX hM hlen c m hy))
    refine (add_le_add h3 h0).trans ?_
    field_simp
    linarith [ht_nonneg (1 : 𝓞 K)]
  have he (m : 𝓞 K) :
      (bump 0 (2 * M) m : ℂ) * kernel c X t m y * star (kernel c X t m z) =
        (f m : ℂ) * wave (mulFr t (y - z)) m := by
    rw [wave_mulFr, mul_comm (y - z), mul_sub, wave_sub]
    simp only [kernel, f, Complex.ofReal_mul, Complex.star_def, map_mul, Complex.conj_ofReal]
    ring
  rw [Finset.sum_congr rfl (fun m _ => he m)]
  have hA : 1 ≤ 1 + ht (1 : 𝓞 K) + 2 * C := by
    linarith [ht_nonneg (1 : 𝓞 K), Nat.cast_nonneg (α := ℝ) C]
  have hb := weighted_loss hht hM hA hP (mulFr t (y-z)) f hf hs hd
  simpa only [loss, mulFr_apply, mul_one, corrConst] using hb

end CMGoldNine.Slice
end
