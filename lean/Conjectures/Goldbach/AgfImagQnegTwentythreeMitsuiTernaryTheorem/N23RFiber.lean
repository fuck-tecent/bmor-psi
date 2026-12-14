import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23RClass

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold.NP
open CMGold.Minor

variable {K : Type} [Field K] [NumberField K]

theorem fiber_of_cover
    {d : ℕ} {T : Finset (Ideal (𝓞 K))} {pick : Ideal (𝓞 K) → Ideal (𝓞 K)}
    {g : Ideal (𝓞 K) → 𝓞 K} {L : ℝ} (hd : 0 < d) (hL : 1 ≤ L)
    (hT : ∀ J ∈ T, J ≠ 0 ∧ J ∣ spanI (d : 𝓞 K))
    (hcover : ∀ I, I ≠ 0 → pick I ∈ T ∧ spanI (g I) = I * pick I ∧
      ht (g I) ≤ L * (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) ∧
      ∀ y : 𝓞 K, (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) * ht y ≤ L * ht (g I * y))
    {H : ℝ} (hH : 1 ≤ H) :
    ∃ C : ℕ, ∀ (R : ℝ), 1 ≤ R → ∀ (I : Ideal (𝓞 K)) (s : Finset (𝓞 K)),
      (∀ y ∈ s, spanI y = I ∧ ht y ≤ H * R ∧ R ^ deg K ≤ H * nrm y) → s.card ≤ C := by
  let T' := cube K ⌈H * (L * ((d:ℝ) * H))⌉₊
  refine ⟨T'.card, fun R hR I s hs => ?_⟩
  rcases s.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · simp [he]
  have hRp := zero_lt_one.trans_le hR
  have hI : I ≠ 0 := by
    intro he
    obtain ⟨h,_,hn⟩ := hs x hx
    rw [← absNorm_spanI, h, he, map_zero, Nat.cast_zero, mul_zero] at hn
    exact (pow_pos hRp _).not_ge hn
  obtain ⟨hJ, hm, _, hdiv⟩ := hcover I hI
  obtain ⟨F,hF⟩ := (hT _ hJ).2
  have hxdiv : ∀ y ∈ s, ∃ u : 𝓞 K, (d : 𝓞 K) * y = g I * u := by
    intro y hy
    apply divide_forward hm hF
    rw [(hs y hy).1]
  choose! f hf using hxdiv
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro y hy
    obtain ⟨h,hh,hn⟩ := hs y hy
    let t := (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ))
    have hroot : R ≤ H * t := by
      apply le_of_pow_le_pow_left₀ (deg_pos K).ne' (by unfold t; positivity)
      rw [mul_pow, show t ^ deg K = (Ideal.absNorm I : ℝ) by
        unfold t
        rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (deg_pos K).ne']]
      rw [← h, absNorm_spanI]
      have hpow : H ≤ H ^ deg K := by
        simpa only [pow_one] using pow_le_pow_right₀ hH (show 1 ≤ deg K from deg_pos K)
      exact hn.trans (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
    have hq := hdiv (f y)
    rw [← hf y hy, ht_dilate] at hq
    apply mem_cube.mpr
    refine le_trans ?_ (Nat.le_ceil _)
    apply le_of_mul_le_mul_left _ hRp
    calc
      _ ≤ (H * t) * ht (f y) := mul_le_mul_of_nonneg_right hroot (ht_nonneg _)
      _ = H * (t * ht (f y)) := mul_assoc _ _ _
      _ ≤ H * (L * ((d : ℝ) * (H * R))) :=
        mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)) (zero_le_one.trans hL)))
          (zero_le_one.trans hH)
      _ = _ := by ring
  · intro y hy z hz he
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne' : (d : 𝓞 K) ≠ 0)
    rw [hf y hy, hf z hz, he]

end CMGold.NP
end
