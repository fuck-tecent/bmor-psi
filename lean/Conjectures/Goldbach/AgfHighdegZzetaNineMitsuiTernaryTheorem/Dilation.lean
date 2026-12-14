import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SmPartial
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.CycloCounts

open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K]

variable {ξ : Ideal (𝓞 K) →*₀ ℂ} {δ D : ℝ}

private theorem ball_zero (K : Type) [Field K] [NumberField K] :
    idealBall K 0 = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr (fun I hI => ?_)
  obtain ⟨hi, hn⟩ := mem_idealBall.mp hI
  exact hi (Ideal.absNorm_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn))

private theorem partial_linear_bound (hξ : ∀ I, ‖ξ I‖ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖qDirSum ξ n‖ ≤ C * n := by
  obtain ⟨C, hC⟩ := (tendsto_card_idealBall_div K).bddAbove_range
  refine ⟨max C 0, le_max_right _ _, fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn, qDirSum, ball_zero]
  have hc : ((idealBall K n).card : ℝ) / n ≤ C := hC (Set.mem_range_self n)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ idealBall K n, (1 : ℝ) := Finset.sum_le_sum fun I _ => hξ I
    _ = ((idealBall K n).card : ℝ) := by simp
    _ ≤ max C 0 * (n : ℝ) := (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mp
      (hc.trans (le_max_left _ _))

private theorem sq_mul_smRatio (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) :
    (N : ℂ) ^ 2 * smRatio ξ N = ∑ i ∈ Finset.range N, qDirSum ξ i := by
  rw [smRatio_eq_partial]
  by_cases hN : N = 0
  · simp [hN]
  · exact mul_div_cancel₀ _ (by positivity)

private theorem smRatio_scaled_sub {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖qDirSum ξ n‖ ≤ C * n) {m n : ℕ} (hmn : m ≤ n) :
    ‖(n : ℂ) ^ 2 * smRatio ξ n - (m : ℂ) ^ 2 * smRatio ξ m‖ ≤
      C * ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
  rw [sq_mul_smRatio, sq_mul_smRatio, ← Finset.sum_Ico_eq_sub _ hmn]
  calc
    _ ≤ ∑ i ∈ Finset.Ico m n, ‖qDirSum ξ i‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.Ico m n, C * (n : ℝ) := by
      refine Finset.sum_le_sum fun i hi => (hb i).trans ?_
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.mem_Ico.mp hi).2.le) hC
    _ = ((n : ℝ) - m) * (C * n) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmn]
    _ ≤ C * ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
      have hn : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith only [mul_nonneg (sub_nonneg.mpr hn) (mul_nonneg hC (Nat.cast_nonneg m))]

private theorem smRatio_norm_bound {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖qDirSum ξ n‖ ≤ C * n) (n : ℕ) : ‖smRatio ξ n‖ ≤ C := by
  by_cases hn : n = 0
  · simpa [hn, smRatio] using hC
  have h := smRatio_scaled_sub hC hb (Nat.zero_le n)
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, sub_zero, norm_mul, norm_pow, Complex.norm_natCast] at h
  rw [mul_comm C] at h
  exact le_of_mul_le_mul_left h (by positivity)

private theorem smRatio_variation {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖qDirSum ξ n‖ ≤ C * n) {m n : ℕ} (hmn : m ≤ n) (hn : 0 < n) :
    ‖smRatio ξ n - smRatio ξ m‖ ≤ 2 * C * (1 - ((m : ℝ) / n) ^ 2) := by
  have hs : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
  have hnorm : ‖(n : ℂ) ^ 2 - (m : ℂ) ^ 2‖ = (n : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
    rw [← Complex.ofReal_natCast n, ← Complex.ofReal_natCast m, ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hs)]
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) ^ 2 by positivity)
  calc
    _ = ‖(n : ℂ) ^ 2 * (smRatio ξ n - smRatio ξ m)‖ := by
      rw [norm_mul, norm_pow, Complex.norm_natCast]
    _ = ‖((n : ℂ) ^ 2 * smRatio ξ n - (m : ℂ) ^ 2 * smRatio ξ m) -
        ((n : ℂ) ^ 2 - (m : ℂ) ^ 2) * smRatio ξ m‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ ≤ C * ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) + ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) * C := by
      rw [norm_mul, hnorm]
      exact add_le_add (smRatio_scaled_sub hC hb hmn)
        (mul_le_mul_of_nonneg_left (smRatio_norm_bound hC hb _) (sub_nonneg.mpr hs))
    _ = _ := by field_simp; ring

/-- The multiples of a fixed index by perfect powers have relative gaps
tending to zero. -/
private theorem dilation_grid {d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m) :
    ∃ k : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ k n ^ d * m ≤ n) ∧
      Tendsto (fun n : ℕ => ((k n ^ d * m : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let t (n : ℕ) : ℝ := ((n : ℝ) / m) ^ (d : ℝ)⁻¹
  let k (n : ℕ) := ⌊t n⌋₊
  have ht : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hd')).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const hm')
  have hp (n : ℕ) : t n ^ d = (n : ℝ) / m :=
    Real.rpow_inv_natCast_pow (by positivity) hd.ne'
  refine ⟨k, ?_, ?_⟩
  · filter_upwards [(tendsto_nat_floor_atTop.comp ht).eventually (eventually_ge_atTop 1)]
      with n hn
    refine ⟨hn, ?_⟩
    have hk : (k n : ℝ) ≤ t n := Nat.floor_le (by unfold t; positivity)
    have hk' := pow_le_pow_left₀ (Nat.cast_nonneg _) hk d
    rw [hp] at hk'
    exact_mod_cast (le_div_iff₀ hm').mp hk'
  · have h : Tendsto (fun n => ((k n : ℝ) / t n) ^ d) atTop (𝓝 1) := by
      simpa only [Function.comp_def, one_pow] using
        ((tendsto_nat_floor_div_atTop (R := ℝ)).comp ht).pow d
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_pow, hp, Nat.cast_mul, Nat.cast_pow]
    field_simp

private theorem smRatio_dilate (hd : DilationBound ξ δ D) {N k : ℕ}
    (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ‖smRatio ξ (k ^ deg K * N) - smRatio ξ N‖ ≤ D * (N : ℝ) ^ (-δ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hkp : 0 < (k : ℝ) := by exact_mod_cast hk
  have he : smRatio ξ (k ^ deg K * N) - smRatio ξ N =
      (smCount ξ (k ^ deg K * N) - (k : ℂ) ^ deg K * smCount ξ N) /
        ((k : ℂ) ^ deg K * N) := by
    rw [smRatio, smRatio, Nat.cast_mul, Nat.cast_pow]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    field_simp
  rw [he, norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (hd N k hN hk).trans_eq ?_
  rw [Real.rpow_sub hn, Real.rpow_one, Real.rpow_neg hn.le]
  ring

private theorem smRatio_limit_bound {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖qDirSum ξ n‖ ≤ C * n) (hd : DilationBound ξ δ D)
    {b : ℂ} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (ht : Tendsto (smRatio ξ ∘ φ) atTop (𝓝 b)) {m : ℕ} (hm : 1 ≤ m) :
    ‖smRatio ξ m - b‖ ≤ D * (m : ℝ) ^ (-δ) := by
  obtain ⟨k, hk, hl⟩ := dilation_grid (deg_pos K) hm
  have hl' : Tendsto (fun n : ℕ =>
      2 * C * (1 - (((k n ^ deg K * m : ℕ) : ℝ) / n) ^ 2) + D * (m : ℝ) ^ (-δ))
      atTop (𝓝 (D * (m : ℝ) ^ (-δ))) := by
    simpa only [one_pow, sub_self, mul_zero, zero_add] using
      (((hl.pow 2).const_sub 1).const_mul (2 * C)).add_const (D * (m : ℝ) ^ (-δ))
  rw [norm_sub_rev]
  apply le_of_tendsto_of_tendsto (ht.sub_const (smRatio ξ m)).norm (hl'.comp hφ)
  filter_upwards [hφ.eventually hk, hφ.eventually (eventually_gt_atTop 0)] with n hkn hn
  let j := k (φ n) ^ deg K * m
  calc
    _ = ‖(smRatio ξ (φ n) - smRatio ξ j) + (smRatio ξ j - smRatio ξ m)‖ := by
      rw [sub_add_sub_cancel, Function.comp_apply]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add (smRatio_variation hC hb hkn.2 hn) (smRatio_dilate hd hm hkn.1)

/-- A bound at all positive integral dilates already determines a unique
main term, with no increase of the error constant. -/
theorem sm_limit {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ I, ‖ξ I‖ ≤ 1) {δ D : ℝ}
    (hδ : 0 < δ) (_hD : 1 ≤ D) (hd : DilationBound ξ δ D) :
    ∃ b : ℂ, SmError ξ δ D b ∧ Tendsto (smRatio ξ) atTop (𝓝 b) := by
  obtain ⟨C, hC, hb⟩ := partial_linear_bound hξ
  have hmem (n : ℕ) : smRatio ξ n ∈ Metric.closedBall (0 : ℂ) C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact smRatio_norm_bound hC hb n
  obtain ⟨b, _, φ, hφ, ht⟩ := (isCompact_closedBall (0 : ℂ) C).tendsto_subseq hmem
  have h (m : ℕ) (hm : 1 ≤ m) : ‖smRatio ξ m - b‖ ≤ D * (m : ℝ) ^ (-δ) :=
    smRatio_limit_bound hC hb hd hφ.tendsto_atTop ht hm
  refine ⟨b, ?_, ?_⟩
  · intro N hN
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    have he : smCount ξ N - (N : ℂ) * b = (N : ℂ) * (smRatio ξ N - b) := by
      rw [smRatio, mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))]
    rw [he, norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (h N hN) hn.le).trans_eq ?_
    rw [Real.rpow_sub hn, Real.rpow_one, Real.rpow_neg hn.le]
    ring
  · have he : Tendsto (fun n : ℕ => D * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul D
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' _ _ he
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · exact (eventually_ge_atTop 1).mono fun n hn => h n hn

/-- The triangular average of a function with linear growth has half
its leading coefficient. Bound the normalized errors by their Cesaro means. -/
private theorem triangular_mean {u : ℕ → ℝ} {r : ℝ} (hu0 : u 0 = 0)
    (hu : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 r)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, u n) / (N : ℝ) ^ 2) atTop (𝓝 (r / 2)) := by
  let e (n : ℕ) := u n / n - r
  have he : Tendsto (fun n => ‖e n‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hu.sub_const r).norm
  have haux (n : ℕ) : u n - (n : ℝ) * r = (n : ℝ) * e n := by
    by_cases hn : n = 0
    · simp [hn, hu0]
    · unfold e
      rw [mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
  have herr : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, (u n - (n : ℝ) * r)) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he.cesaro
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [sub_zero, norm_div, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg N)]
    calc
      _ ≤ (∑ n ∈ Finset.range N, (N : ℝ) * ‖e n‖) / (N : ℝ) ^ 2 := by
        refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (sq_nonneg _)
        refine Finset.sum_le_sum fun n hn => ?_
        rw [haux, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hn).le)
          (norm_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; field_simp
  have hmain : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, (n : ℝ) * r) / (N : ℝ) ^ 2) atTop (𝓝 (r / 2)) := by
    have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun n : ℕ => (1 - (n : ℝ)⁻¹) * (r / 2)) atTop (𝓝 (r / 2)) := by
      simpa only [sub_zero, one_mul] using (hi.const_sub 1).mul_const (r / 2)
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hs : (∑ i ∈ Finset.range N, (i : ℝ)) * 2 = (N : ℝ) * (N - 1 : ℝ) := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_range_id_mul_two N)
      simpa only [Nat.cast_mul, Nat.cast_sub hN, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_one] using h
    have hs' := (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr hs
    rw [← Finset.sum_mul, hs']
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    field_simp
  have h := herr.add hmain
  rw [zero_add] at h
  exact h.congr (fun N => by rw [Finset.sum_sub_distrib, ← add_div, sub_add_cancel])

theorem sm_limit_idealOne (K : Type) [Field K] [NumberField K] :
    Tendsto (smRatio (idealOne K)) atTop (𝓝 ((dedekindZeta_residue K : ℂ) / 2)) := by
  have h := triangular_mean (u := fun n => ((idealBall K n).card : ℝ))
    (by simp [ball_zero]) (tendsto_card_idealBall_div K)
  rw [show smRatio (idealOne K) = _ from funext (smRatio_eq_partial (idealOne K))]
  simpa only [smRatio_eq_partial, qDirSum_idealOne, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_ofNat] using h.ofReal

/-- An additional twisted dilation with nontrivial multiplier forces the
limit of the normalized means to vanish. -/
theorem sm_limit_zero_of_twist {b z : ℂ} {m : ℕ} {E : ℝ}
    (ht : Tendsto (smRatio ξ) atTop (𝓝 b)) (hm : 1 ≤ m)
    (hz : z ≠ 1) (hδ : 0 < δ)
    (h : ∀ N : ℕ, 1 ≤ N →
      ‖smCount ξ (m * N) - (m : ℂ) * z * smCount ξ N‖ ≤ E * (N : ℝ) ^ (1 - δ)) :
    b = 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hs : Tendsto (fun n : ℕ => m * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id
  have he : Tendsto (fun n : ℕ => E * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul E
  have hlim : ‖(m : ℂ) * b - (m : ℂ) * z * b‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto
      (((ht.comp hs).const_mul (m : ℂ)).sub (ht.const_mul ((m : ℂ) * z))).norm he
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    have hid : (m : ℂ) * smRatio ξ (m * N) - (m : ℂ) * z * smRatio ξ N =
        (smCount ξ (m * N) - (m : ℂ) * z * smCount ξ N) / (N : ℂ) := by
      rw [smRatio, smRatio, Nat.cast_mul]
      field_simp
    rw [Function.comp_apply, hid, norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ hn).mpr
    refine (h N hN).trans_eq ?_
    rw [Real.rpow_sub hn, Real.rpow_one, Real.rpow_neg hn.le]
    ring
  have heq := sub_eq_zero.mp (norm_le_zero_iff.mp hlim)
  rw [mul_assoc] at heq
  have hb := mul_left_cancel₀ hm0 heq
  by_contra hb'
  exact hz (mul_right_cancel₀ hb' (hb.symm.trans (one_mul b).symm))

end CMGoldNine
end
