import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.ArcGeometry

open Finset MeasureTheory

namespace KcSqrtLogArcs

theorem major_mono {H G G' : ℝ} (hH : 0 < H) (hGG : G ≤ G') :
    major H G ⊆ major H G' := by
  intro x hx
  simp only [major, Set.mem_iUnion, exists_prop] at hx ⊢
  obtain ⟨q, hq, a, ha, hx, hl, hu⟩ := hx
  have hq' := Finset.mem_Icc.mp hq
  have hrad : 4*G/(q*H) ≤ 4*G'/(q*H) := by gcongr
  refine ⟨q, Finset.mem_Icc.mpr ⟨hq'.1, hq'.2.trans (Nat.floor_mono (by linarith))⟩,
    a, ha, hx, ?_, ?_⟩ <;> linarith

private theorem integral_cover {U : Set ℝ} (hU : MeasurableSet U)
    (hu : U ⊆ Set.Icc 0 1) {f : ℝ → ℝ} (hf : IntegrableOn f U)
    (A : ℕ → Set ℝ) (hA : ∀ j, MeasurableSet (A j))
    (hsub : ∀ j, A j ⊆ Set.Icc 0 1) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    {F : ℝ} (hF : 0 ≤ F) (J : ℕ)
    (hcover : ∀ x ∈ U, f x ≤ F ∨ ∃ j ∈ range J, x ∈ A j ∧ f x ≤ b j) :
    (∫ x in U, f x) ≤ F + ∑ j ∈ range J, volume.real (A j) * b j := by
  classical
  let g (j : ℕ) := (A j).indicator (fun _ => b j)
  have hmeasure {V : Set ℝ} (hV : V ⊆ Set.Icc 0 1) : volume V ≠ ⊤ :=
    ((measure_mono hV).trans_lt measure_Icc_lt_top).ne
  have hg j : Integrable (g j) :=
    (integrableOn_const (hmeasure (hsub j))).integrable_indicator (hA j)
  have hg0 j x : 0 ≤ g j x := Set.indicator_nonneg (fun _ _ => hb j) _
  have hsum := integrable_finsetSum (range J) (fun j _ => hg j)
  have hvol : volume.real U ≤ 1 := by
    have h := measureReal_mono (μ := volume) hu measure_Icc_lt_top.ne
    simpa only [Real.volume_real_Icc_of_le zero_le_one, sub_zero] using h
  calc
    _ ≤ ∫ x in U, F + ∑ j ∈ range J, g j x := by
      apply setIntegral_mono_on hf ((integrableOn_const (hmeasure hu)).add hsum.integrableOn) hU
      intro x hx
      change f x ≤ F + ∑ j ∈ range J, g j x
      rcases hcover x hx with h | ⟨j, hj, hmem, h⟩
      · exact h.trans (le_add_of_nonneg_right (sum_nonneg (s := range J) fun i _ => hg0 i x))
      · have hjx : b j = g j x := (Set.indicator_of_mem hmem (fun _ => b j)).symm
        exact h.trans (hjx.le.trans ((single_le_sum (fun i _ => hg0 i x) hj).trans
          (le_add_of_nonneg_left hF)))
    _ = volume.real U * F + ∫ x in U, ∑ j ∈ range J, g j x := by
      rw [integral_add (integrableOn_const (hmeasure hu)) hsum.integrableOn, setIntegral_const, smul_eq_mul]
    _ ≤ F + ∫ x, ∑ j ∈ range J, g j x := by
      apply add_le_add
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hvol hF
      · exact setIntegral_le_integral hsum
          (Filter.Eventually.of_forall fun x => sum_nonneg fun j _ => hg0 j x)
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => hg j)]
      congr 1
      apply sum_congr rfl
      intro j _
      dsimp only [g]
      rw [integral_indicator (hA j), setIntegral_const, smul_eq_mul]

theorem minor_moment_of_pointwise {H P Z F K v : ℝ} (hH : 0 < H) (hP : 0 < P)
    (hF : 0 ≤ F) (hK : 0 ≤ K) (hv : 3 ≤ v) (s : ℕ) (T : ℝ → ℂ)
    (hT : Continuous T)
    (hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1 \ major H P,
      ‖T x‖^s ≤ F ∨ ∃ ψ : ℝ, P ≤ ψ ∧ ψ ≤ Z ∧ x ∈ major H ψ ∧
        ‖T x‖^s ≤ K*ψ^(-v)) :
    (∫ x in Set.Icc (0 : ℝ) 1 \ major H P, ‖T x‖^s) ≤ F + 512*K*P^(2-v)/H := by
  classical
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (Z/P) (by norm_num : (1:ℝ) < 2)
  let G (j : ℕ) : ℝ := (2:ℝ)^j*P
  have hG j : 0 < G j := mul_pos (by positivity) hP
  let U := Set.Icc (0:ℝ) 1 \ major H P
  have hU : MeasurableSet U := measurableSet_Icc.diff (major_measurable H P)
  have hsub : U ⊆ Set.Icc (0:ℝ) 1 := Set.sdiff_subset
  have hi : IntegrableOn (fun x => ‖T x‖^s) U :=
    ((hT.norm.pow s).continuousOn.integrableOn_compact isCompact_Icc).mono_set hsub
  have hc := integral_cover hU hsub hi (fun j => major H (2*G j))
    (fun _ => major_measurable _ _) (fun _ => major_subset _ _)
    (fun j => K * (G j)^(-v)) (fun j => mul_nonneg hK (Real.rpow_nonneg (hG j).le _)) hF J
  have cover : (∫ x in U, ‖T x‖^s) ≤
      F + ∑ j ∈ range J, volume.real (major H (2*G j)) * (K*(G j)^(-v)) := by
    apply hc
    intro x hx
    rcases hpoint x hx with hf | ⟨ψ, hpψ, hψz, hmem, hψ⟩
    · exact Or.inl hf
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ((one_le_div hP).mpr hpψ) (by norm_num : (1:ℝ) < 2)
    have hjJ : j < J := by
      by_contra! h
      have hpow : (2:ℝ)^J ≤ 2^j := pow_le_pow_right₀ (by norm_num) h
      linarith only [hpow, hj, div_le_div_of_nonneg_right hψz hP.le, hJ]
    have hlo : G j ≤ ψ := (le_div_iff₀ hP).mp hj
    have hhi : ψ ≤ 2*G j := by
      have h := (div_lt_iff₀ hP).mp hj'
      rw [pow_succ] at h
      dsimp [G]
      linarith
    exact Or.inr ⟨j, mem_range.mpr hjJ, major_mono hH hhi hmem,
      hψ.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hG j) hlo (by linarith)) hK)⟩
  have hterm (j : ℕ) :
      volume.real (major H (2*G j)) * (K*(G j)^(-v)) ≤
        (256*K*P^(2-v)/H)*(1/2 : ℝ)^j := by
    have he : G j ^ (2:ℕ) * G j ^ (-v) = (G j)^(2-v) := by
      rw [← Real.rpow_two, ← Real.rpow_add (hG j)]; rfl
    have hr : ((2:ℝ)^j)^(2-v) ≤ (1/2 : ℝ)^j := by
      calc
        _ ≤ ((2:ℝ)^j)^(-1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
        _ = _ := by rw [Real.rpow_neg_one, one_div, inv_pow]
    calc
      _ ≤ (64*(2*G j)^2/H)*(K*(G j)^(-v)) := mul_le_mul_of_nonneg_right
        (volume_major hH (by linarith [hG j])) (mul_nonneg hK (Real.rpow_nonneg (hG j).le _))
      _ = (256*K/H)*(G j ^ (2:ℕ) * G j ^ (-v)) := by ring
      _ = (256*K*P^(2-v)/H)*(((2:ℝ)^j)^(2-v)) := by
        rw [he]
        dsimp only [G]
        rw [Real.mul_rpow (by positivity) hP.le]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)
  calc
    _ ≤ _ := cover
    _ ≤ F + ∑ j ∈ range J, (256*K*P^(2-v)/H)*(1/2 : ℝ)^j :=
      by exact add_le_add le_rfl (sum_le_sum fun j _ => hterm j)
    _ = F + (256*K*P^(2-v)/H)*∑ j ∈ range J, (1/2 : ℝ)^j := by rw [mul_sum]
    _ ≤ F + (256*K*P^(2-v)/H)*2 := by
      gcongr
      exact sum_geometric_two_le J
    _ = _ := by ring

end KcSqrtLogArcs
