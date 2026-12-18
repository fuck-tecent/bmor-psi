import Conjectures.TriangleLogSaving.SB3.Core

open Complex Real Filter Finset Set MeasureTheory
open scoped Topology Classical ComplexConjugate
open LixiangAnalyticNumberTheory.RiemannZeta
open LixiangAnalyticNumberTheory.PrimeDistribution
open Conjectures.TriangleLogSaving.SB3Aux

private lemma strictMono_nat_add_two {N : ℕ → ℕ} (hmono : StrictMono N) (h1 : 3 ≤ N 1) :
    ∀ k : ℕ, 1 ≤ k → k + 2 ≤ N k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact h1
    | succ r =>
      have hprev := ih (by omega)
      have hlt : N (r + 1) < N (r + 1 + 1) := hmono (by omega)
      omega

private lemma log_two_add_ge_one {j : ℕ} (hj : 1 ≤ j) : 1 ≤ Real.log (2 + (j : ℝ)) := by
  have h3 : (3 : ℝ) ≤ 2 + (j : ℝ) := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (2 + (j : ℝ)) := Real.log_le_log (Real.exp_pos 1) (he.trans h3)

private lemma exists_rat_Ioo_not_mem (j : ℕ) (S : Finset ℝ) :
    ∃ q : ℚ, (j : ℚ) < q ∧ q < (j : ℚ) + 1 ∧ (q : ℝ) ∉ S := by
  let f : ℕ → ℚ := fun n => (j : ℚ) + 1 / ((n : ℚ) + 2)
  have hinj : Function.Injective (fun n : ℕ => (f n : ℝ)) := by
    intro a b hab
    have h1 : (j : ℝ) + 1 / ((a : ℝ) + 2) = (j : ℝ) + 1 / ((b : ℝ) + 2) := by
      simpa [f] using hab
    have h2 : (1 : ℝ) / ((a : ℝ) + 2) = 1 / ((b : ℝ) + 2) := add_left_cancel h1
    have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
    have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
    have h3 : (a : ℝ) + 2 = (b : ℝ) + 2 := by
      field_simp [ha.ne', hb.ne'] at h2
      linarith
    exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
  let img : Finset ℝ := (Finset.range (S.card + 1)).image (fun n => (f n : ℝ))
  have hcard : img.card = S.card + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hnot_sub : ¬ img ⊆ S := by
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨y, hy_img, hy_notS⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hy_img
  refine ⟨f n, ?_, ?_, hy_notS⟩
  · dsimp only [f]
    have hpos : (0 : ℚ) < 1 / ((n : ℚ) + 2) := by positivity
    linarith
  · dsimp only [f]
    have hlt1 : (1 : ℚ) / ((n : ℚ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
      linarith
    linarith

private lemma sbPath_on_edge_iff {σ T : ℝ} (_hσ : σ < 2) (hT : 0 < T) {t : ℝ} (_ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (sbPath σ T t).re = σ ∨ (sbPath σ T t).re = 2 ∨ |(sbPath σ T t).im| = T := by
  by_cases h1 : t ≤ 1 / 4
  · right; right
    unfold sbPath
    have hle : min 1 (min (4 * t - 1) (4 - 4 * t)) ≤ 0 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    simp [max_eq_left hle, abs_of_pos hT]
  · by_cases h2 : t ≤ 1 / 2
    · right; left
      unfold sbPath
      have hge : 1 ≤ min (4 * t) (3 - 4 * t) := le_min (by linarith) (by linarith)
      simp [min_eq_left hge]
    · by_cases h3 : t ≤ 3 / 4
      · right; right
        unfold sbPath
        have hge : 1 ≤ min (4 * t - 1) (4 - 4 * t) := le_min (by linarith) (by linarith)
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        rw [min_eq_left hge, max_eq_right zero_le_one]
        have heq : -T + 2 * T * 1 = T := by ring
        rw [heq, abs_of_pos hT]
      · left
        unfold sbPath
        have hle : min 1 (min (4 * t) (3 - 4 * t)) ≤ 0 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
        simp [max_eq_left hle]

private lemma sb3_forward (hRH : RiemannHypothesis)
    (P : ℕ → Bool) (θ C D : ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 4) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hA : ∀ x : ℝ, 1 ≤ x → |sbA P x - x| ≤ C * x ^ θ)
    (hcrit : ∀ s : ℂ, θ < s.re → sbF P 0 s = 0 → s.re = 1 / 2)
    (hcnt : ∀ t : ℝ, 0 ≤ t → ∃ a b : ℕ, sbNum (sbF P 0) θ t a ∧ sbNum sbZ θ t b ∧
      |(a : ℝ) - (b : ℝ)| ≤ D * Real.log (2 + t))
    (hR : ∀ j : ℕ, ∃ N : ℕ, j + 3 ≤ N ∧ (j : ℝ) < sbR P N) :
    ∃ (θq : ℚ) (Cn Dn : ℕ) (T r : ℕ → ℚ) (N : ℕ → ℕ),
      sbValid θq Cn Dn T r ∧ StrictMono N ∧ 3 ≤ N 1 ∧
      ∀ J : ℕ, 1 ≤ J → ∃ (Q : ℕ → Bool) (M : ℕ), N J ≤ M ∧
        (∀ x : ℝ, 1 ≤ x → x ≤ (M : ℝ) → |sbA Q x - x| ≤ (Cn : ℝ) * x ^ (θq : ℝ)) ∧
        ∀ j ∈ Finset.Icc 1 J, (j : ℝ) < sbR Q (N j) ∧
          sbTail M θq Cn j (T j) ≤ (r j : ℝ) ∧ sbTest Q M θq Dn j (T j) (r j) 2 := by
  obtain ⟨θq, hθ_lt, hθq_lt⟩ := exists_rat_btwn hθ1
  have hθq_pos_R : (0 : ℝ) < (θq : ℝ) := hθ0.trans hθ_lt
  have hθq_pos : (0 : ℚ) < θq := by exact_mod_cast hθq_pos_R
  have hθq_lt_Q : θq < 1 / 4 := by
    have h4 : (θq : ℝ) < ((1 / 4 : ℚ) : ℝ) := by simpa using hθq_lt
    exact_mod_cast h4
  let Cn : ℕ := ⌈C⌉₊
  have hCn1 : 1 ≤ Cn := by
    have : (1 : ℝ) ≤ (Cn : ℝ) := hC.trans (Nat.le_ceil C)
    exact_mod_cast this
  have hC_le_Cn : C ≤ (Cn : ℝ) := Nat.le_ceil C
  have hA_q : ∀ x : ℝ, 1 ≤ x → |sbA P x - x| ≤ (Cn : ℝ) * x ^ (θq : ℝ) := by
    intro x hx
    have hpow : x ^ θ ≤ x ^ (θq : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hθ_lt.le
    calc |sbA P x - x| ≤ C * x ^ θ := hA x hx
      _ ≤ (Cn : ℝ) * x ^ (θq : ℝ) :=
          mul_le_mul hC_le_Cn hpow (Real.rpow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  let m0F : ℕ := analyticOrderNatAt (sbF P 0) (1 / 2 : ℂ)
  let m0Z : ℕ := analyticOrderNatAt sbZ (1 / 2 : ℂ)
  let Dn : ℕ := max 1 ⌈4 * D + (m0F : ℝ) + (m0Z : ℝ)⌉₊
  have hDn1 : 1 ≤ Dn := le_max_left _ _
  have hDn_ge : 4 * D + (m0F : ℝ) + (m0Z : ℝ) ≤ (Dn : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  -- Build T : ℕ → ℚ avoiding all zeros of sbF P 0 and sbZ
  have hT_ex : ∀ j : ℕ, ∃ q : ℚ, (j : ℚ) < q ∧ q < (j : ℚ) + 1 ∧
      (∀ s : ℂ, θ < s.re → |s.im| = (q : ℝ) → sbF P 0 s ≠ 0 ∧ sbZ s ≠ 0) := by
    intro j
    obtain ⟨a, b, ⟨BF, hBF, _⟩, ⟨BZ, hBZ, _⟩, _⟩ := hcnt ((j : ℝ) + 1) (by positivity)
    let Bad : Finset ℝ := (BF ∪ BZ).image Complex.im
    obtain ⟨q, hq1, hq2, hq_not⟩ := exists_rat_Ioo_not_mem j Bad
    refine ⟨q, hq1, hq2, fun s hs him => ?_⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      have : (j : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hq_le : (q : ℝ) ≤ (j : ℝ) + 1 := by
      have : (q : ℝ) < (j : ℝ) + 1 := by exact_mod_cast hq2
      linarith
    constructor
    · intro hF0
      apply hq_not
      rcases eq_or_eq_neg_of_abs_eq him with hpos | hneg
      · have hsBF : s ∈ BF := (hBF s).mpr ⟨hs, hpos.symm ▸ hq_pos, hpos.symm ▸ hq_le, hF0⟩
        exact Finset.mem_image.mpr ⟨s, Finset.mem_union_left _ hsBF, hpos⟩
      · have hcF0 : sbF P 0 (conj s) = 0 := by rw [sbF_zero_conj, hF0, map_zero]
        have hcim : (conj s).im = (q : ℝ) := by simp [hneg]
        have hcsBF : conj s ∈ BF := (hBF (conj s)).mpr
          ⟨by simpa using hs, hcim.symm ▸ hq_pos, hcim.symm ▸ hq_le, hcF0⟩
        exact Finset.mem_image.mpr ⟨conj s, Finset.mem_union_left _ hcsBF, hcim⟩
    · intro hZ0
      apply hq_not
      rcases eq_or_eq_neg_of_abs_eq him with hpos | hneg
      · have hsBZ : s ∈ BZ := (hBZ s).mpr ⟨hs, hpos.symm ▸ hq_pos, hpos.symm ▸ hq_le, hZ0⟩
        exact Finset.mem_image.mpr ⟨s, Finset.mem_union_right _ hsBZ, hpos⟩
      · have hcZ0 : sbZ (conj s) = 0 := by rw [sbZ_conj, hZ0, map_zero]
        have hcim : (conj s).im = (q : ℝ) := by simp [hneg]
        have hcsBZ : conj s ∈ BZ := (hBZ (conj s)).mpr
          ⟨by simpa using hs, hcim.symm ▸ hq_pos, hcim.symm ▸ hq_le, hcZ0⟩
        exact Finset.mem_image.mpr ⟨conj s, Finset.mem_union_right _ hcsBZ, hcim⟩
  choose T hT1 hT2 hT_nz using hT_ex
  -- Analyticity of sbF P 0 on {θ < s.re}
  have hF_an : AnalyticOnNhd ℂ (sbF P 0) {s : ℂ | θ < s.re} :=
    (sbF_from_SB1 hC hθ0 hθ1 hA).1
  -- Build r : ℕ → ℚ with 3 * r j ≤ ‖sbF P 0 s‖ on K_j
  have hr_ex : ∀ j : ℕ, ∃ rq : ℚ, 0 < rq ∧
      (1 ≤ j →
        let σ := (θq : ℝ) + (1 / 2 - (θq : ℝ)) / ((j : ℝ) + 1)
        ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → |s.im| ≤ (T j : ℝ) →
          (1 / (j : ℝ) ≤ |s.re - 1 / 2| ∨ s ∈ sbPath σ (T j : ℝ) '' Set.Icc 0 1) →
          3 * (rq : ℝ) ≤ ‖sbF P 0 s‖) := by
    intro j
    by_cases hj : 1 ≤ j
    · let σ : ℝ := (θq : ℝ) + (1 / 2 - (θq : ℝ)) / ((j : ℝ) + 1)
      have hσ_gt : θ < σ := by
        dsimp only [σ]
        have : (0 : ℝ) < (1 / 2 - (θq : ℝ)) / ((j : ℝ) + 1) := div_pos (by linarith) (by positivity)
        linarith
      have hσ_half : σ < 1 / 2 := by
        dsimp only [σ]
        have h2 : (2 : ℝ) ≤ (j : ℝ) + 1 := by
          have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
          linarith
        have hdiv : (1 / 2 - (θq : ℝ)) / ((j : ℝ) + 1) < 1 / 2 - (θq : ℝ) := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
        linarith
      have hTj_pos : (0 : ℝ) < (T j : ℝ) := by
        have : (j : ℝ) < (T j : ℝ) := by exact_mod_cast hT1 j
        linarith [Nat.cast_nonneg (α := ℝ) j]
      let Rj : Set ℂ := {s : ℂ | σ ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ (T j : ℝ)}
      let Kj : Set ℂ := Rj ∩
        ({s : ℂ | 1 / (j : ℝ) ≤ |s.re - 1 / 2|} ∪ sbPath σ (T j : ℝ) '' Set.Icc (0 : ℝ) 1)
      have hRj_comp : IsCompact Rj := by
        have h1 : Rj = Complex.equivRealProdCLM.symm '' (Set.Icc σ 2 ×ˢ Set.Icc (-(T j : ℝ)) (T j : ℝ)) := by
          ext s
          simp only [Rj, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc, abs_le]
          constructor
          · intro hs
            refine ⟨(s.re, s.im), ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩, by apply Complex.ext <;> simp⟩
          · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, rfl⟩
            exact ⟨by simpa using hx1, by simpa using hx2, ⟨by simpa using hy1, by simpa using hy2⟩⟩
        rw [h1]
        exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
      have hKj_closed_sub : IsClosed
          ({s : ℂ | 1 / (j : ℝ) ≤ |s.re - 1 / 2|} ∪ sbPath σ (T j : ℝ) '' Set.Icc (0 : ℝ) 1) := by
        refine IsClosed.union ?_ ?_
        · exact isClosed_le continuous_const ((Complex.continuous_re.sub continuous_const).abs)
        · exact (isCompact_Icc.image (sbPath_continuous σ (T j : ℝ))).isClosed
      have hKj_comp : IsCompact Kj := hRj_comp.inter_right hKj_closed_sub
      have hKj_ne : Kj.Nonempty := by
        refine ⟨(2 : ℂ), ⟨by simp; linarith, by simp, by simp [hTj_pos.le]⟩, Or.inl ?_⟩
        have h1j : 1 / (j : ℝ) ≤ 1 := by
          have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
          exact div_le_one_of_le₀ this (by positivity)
        have h2re : |(2 : ℂ).re - 1 / 2| = 3 / 2 := by norm_num
        change 1 / (j : ℝ) ≤ |(2 : ℂ).re - 1 / 2|
        linarith
      have hKj_cont : ContinuousOn (fun s => ‖sbF P 0 s‖) Kj :=
        (hF_an.continuousOn.mono fun s (hs : s ∈ Kj) => hσ_gt.trans_le hs.1.1).norm
      obtain ⟨s₀, hs₀K, hs₀_min⟩ := hKj_comp.exists_isMinOn hKj_ne hKj_cont
      have hs₀_nz : sbF P 0 s₀ ≠ 0 := by
        have hre_gt : θ < s₀.re := hσ_gt.trans_le hs₀K.1.1
        rcases hs₀K.2 with hfar | ⟨t, ht, hpt⟩
        · intro h0
          have hre := hcrit s₀ hre_gt h0
          have hj_pos : (0 : ℝ) < 1 / (j : ℝ) := by
            have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
            exact div_pos one_pos this
          simp only [Set.mem_ofPred_eq, hre, sub_self, abs_zero] at hfar
          linarith
        · subst hpt
          rcases sbPath_on_edge_iff (by linarith : σ < 2) hTj_pos ht with hre1 | hre2 | him
          · intro h0; have := hcrit _ hre_gt h0; linarith
          · intro h0; have := hcrit _ hre_gt h0; linarith
          · exact (hT_nz j _ hre_gt him).1
      have hm_pos : 0 < ‖sbF P 0 s₀‖ / 3 := div_pos (norm_pos_iff.mpr hs₀_nz) (by norm_num)
      obtain ⟨rq, hrq0, hrqm⟩ := exists_rat_btwn hm_pos
      refine ⟨rq, by exact_mod_cast hrq0, fun _ s h1 h2 h3 h4 => ?_⟩
      have hsK : s ∈ Kj := ⟨⟨h1, h2, h3⟩, h4⟩
      have hle := isMinOn_iff.mp hs₀_min s hsK
      linarith
    · exact ⟨1, one_pos, fun h => (hj h).elim⟩
  choose r hr_pos hr_bd using hr_ex
  -- Build strictly increasing N : ℕ → ℕ with 3 ≤ N 1 and j < sbR P (N j) for j ≥ 1
  let N : ℕ → ℕ := fun k =>
    Nat.rec 0 (fun i prev => (hR (max (i + 1) (prev + 1))).choose) k
  have hN_step : ∀ i : ℕ, max (i + 1) (N i + 1) + 3 ≤ N (i + 1) ∧
      ((max (i + 1) (N i + 1) : ℕ) : ℝ) < sbR P (N (i + 1)) := fun i => by
    have hs := (hR (max (i + 1) (N i + 1))).choose_spec
    exact hs
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun i => by
    have := (hN_step i).1
    have : N i + 1 ≤ max (i + 1) (N i + 1) := le_max_right _ _
    omega
  have hN1 : 3 ≤ N 1 := by
    have := (hN_step 0).1
    simp only [zero_add] at this
    have : 1 ≤ max 1 (N 0 + 1) := le_max_left _ _
    omega
  have hN_R : ∀ j : ℕ, 1 ≤ j → (j : ℝ) < sbR P (N j) := by
    intro j hj
    cases j with
    | zero => omega
    | succ i =>
      have h1 := (hN_step i).2
      have h2 : ((i + 1 : ℕ) : ℝ) ≤ ((max (i + 1) (N i + 1) : ℕ) : ℝ) := by
        exact_mod_cast le_max_left (i + 1) (N i + 1)
      exact lt_of_le_of_lt h2 h1
  refine ⟨θq, Cn, Dn, T, r, N,
    ⟨hθq_pos, hθq_lt_Q, hCn1, hDn1, fun j _ => ⟨hT1 j, hT2 j, hr_pos j⟩⟩,
    hN_mono, hN1, ?_⟩
  intro J hJ
  -- Choose M ≥ N J large enough that sbTail M θq Cn j (T j) ≤ r j for all j ∈ Icc 1 J
  have hM_each : ∀ j : ℕ, ∃ Mj : ℕ, 1 ≤ Mj ∧ ∀ M : ℕ, Mj ≤ M →
      sbTail M (θq : ℝ) Cn j (T j : ℝ) ≤ (r j : ℝ) := fun j =>
    exists_M_sbTail_le hθq_lt (by exact_mod_cast hr_pos j)
  choose Mj hMj1 hMj_bd using hM_each
  let M : ℕ := max (N J) ((Finset.Icc 1 J).sup Mj)
  have hNJ_le_M : N J ≤ M := le_max_left _ _
  have hM_ge1 : 1 ≤ M := by
    have h1 : 3 ≤ N J := hN1.trans (hN_mono.monotone hJ)
    omega
  refine ⟨P, M, hNJ_le_M, fun x hx _ => hA_q x hx, ?_⟩
  intro j hj_mem
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_mem).1
  have hMj_le_M : Mj j ≤ M := (Finset.le_sup hj_mem).trans (le_max_right _ _)
  have htail_le : sbTail M (θq : ℝ) Cn j (T j : ℝ) ≤ (r j : ℝ) := hMj_bd j M hMj_le_M
  refine ⟨hN_R j hj1, htail_le, ?_⟩
  let σ : ℝ := (θq : ℝ) + (1 / 2 - (θq : ℝ)) / ((j : ℝ) + 1)
  have hTj_pos : (0 : ℝ) < (T j : ℝ) := by
    have : (j : ℝ) < (T j : ℝ) := by exact_mod_cast hT1 j
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hσ_gt : θ < σ := by
    dsimp only [σ]
    have : (0 : ℝ) < (1 / 2 - (θq : ℝ)) / ((j : ℝ) + 1) := div_pos (by linarith) (by positivity)
    linarith
  have hσ_half : σ < 1 / 2 := by
    dsimp only [σ]
    have h2 : (2 : ℝ) ≤ (j : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      linarith
    have hdiv : (1 / 2 - (θq : ℝ)) / ((j : ℝ) + 1) < 1 / 2 - (θq : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hdiff_rect : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → |s.im| ≤ (T j : ℝ) →
      ‖sbF P 0 s - sbF P M s‖ ≤ (r j : ℝ) := fun s h1 h2 h3 =>
    (sbF_tail_bound hθq_pos_R hθq_lt hCn1 hM_ge1 hTj_pos.le hA_q h1 h2 h3).trans htail_le
  constructor
  · intro s h1 h2 h3 h4
    have hF0_ge : 3 * (r j : ℝ) ≤ ‖sbF P 0 s‖ := hr_bd j hj1 s h1 h2 h3 h4
    have hdiff := hdiff_rect s h1 h2 h3
    have htri := norm_add_le (sbF P 0 s - sbF P M s) (sbF P M s)
    rw [sub_add_cancel] at htri
    linarith
  · -- Winding numbers for sbF P 0, sbF P M, and sbZ
    let U : Set ℂ := {s : ℂ | θ < s.re}
    have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hUc : IsPreconnected U := by
      have hconv : Convex ℝ U := by
        intro x hx y hy a b ha hb hab
        simp only [U, Set.mem_ofPred_eq] at hx hy ⊢
        have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
        rw [hre]
        have hc : a * θ + b * θ = θ := by linear_combination θ * hab
        rcases ha.eq_or_lt with rfl | ha'
        · have : b = 1 := by linarith
          subst this; linarith
        · nlinarith
      exact hconv.isPreconnected
    have hUconj : ∀ s ∈ U, conj s ∈ U := fun s hs => by simpa [U] using hs
    have hRU : {s : ℂ | σ ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ (T j : ℝ)} ⊆ U :=
      fun s hs => hσ_gt.trans_le hs.1
    have hbdryF : ∀ t ∈ Set.Icc (0 : ℝ) 1, sbF P 0 (sbPath σ (T j : ℝ) t) ≠ 0 := by
      intro t ht
      have hm := sbPath_mem_rect (by linarith : σ ≤ 2) hTj_pos.le t
      have hge := hr_bd j hj1 _ hm.1 hm.2.1 hm.2.2 (Or.inr ⟨t, ht, rfl⟩)
      have hrpos : (0 : ℝ) < (r j : ℝ) := by exact_mod_cast hr_pos j
      exact norm_pos_iff.mp (by linarith)
    have hbdryZ : ∀ t ∈ Set.Icc (0 : ℝ) 1, sbZ (sbPath σ (T j : ℝ) t) ≠ 0 := by
      intro t ht
      have hm := sbPath_mem_rect (by linarith : σ ≤ 2) hTj_pos.le t
      have hre_gt : θ < (sbPath σ (T j : ℝ) t).re := hσ_gt.trans_le hm.1
      rcases sbPath_on_edge_iff (by linarith : σ < 2) hTj_pos ht with hre1 | hre2 | him
      · intro h0; have := sbZ_zero_re_half hRH (hθ0.trans hre_gt) h0; linarith
      · intro h0; have := sbZ_zero_re_half hRH (hθ0.trans hre_gt) h0; linarith
      · exact (hT_nz j _ hre_gt him).2
    obtain ⟨mF, hmF, hwF0⟩ := argument_principle_rect_symm hUo hUc hUconj hF_an
      (fun _ _ => sbF_zero_conj) ⟨1, by simp [U]; linarith, by simp [sbF_zero_one]⟩
      hσ_gt hσ_half hTj_pos hRU hcrit hbdryF
    obtain ⟨mZ, hmZ, hwZ⟩ := argument_principle_rect_symm isOpen_univ isPreconnected_univ
      (fun _ _ => Set.mem_univ _) analyticOnNhd_sbZ (fun s _ => sbZ_conj s)
      ⟨1, Set.mem_univ _, by simp [sbZ_one]⟩ hσ_gt hσ_half hTj_pos
      (fun _ _ => Set.mem_univ _) (fun s hs hz => sbZ_zero_re_half hRH (hθ0.trans hs) hz) hbdryZ
    -- Transfer winding from sbF P 0 to sbF P M via Rouché
    have hF0_cont : ContinuousOn (sbF P 0 ∘ sbPath σ (T j : ℝ)) (Set.Icc 0 1) :=
      hF_an.continuousOn.comp (sbPath_continuous σ (T j : ℝ)).continuousOn fun t _ =>
        hRU (sbPath_mem_rect (by linarith) hTj_pos.le t)
    have hFM_cont : ContinuousOn (sbF P M ∘ sbPath σ (T j : ℝ)) (Set.Icc 0 1) :=
      ((continuous_sbF_of_pos P hM_ge1).comp (sbPath_continuous σ (T j : ℝ))).continuousOn
    have hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖sbF P M (sbPath σ (T j : ℝ) t) - sbF P 0 (sbPath σ (T j : ℝ) t)‖ <
        ‖sbF P 0 (sbPath σ (T j : ℝ) t)‖ := by
      intro t ht
      have hm := sbPath_mem_rect (by linarith : σ ≤ 2) hTj_pos.le t
      have hge := hr_bd j hj1 _ hm.1 hm.2.1 hm.2.2 (Or.inr ⟨t, ht, rfl⟩)
      have hdiff := hdiff_rect _ hm.1 hm.2.1 hm.2.2
      rw [norm_sub_rev]
      have hrpos : (0 : ℝ) < (r j : ℝ) := by exact_mod_cast hr_pos j
      linarith
    have hwFM := sbWind_rouche hF0_cont hFM_cont
      (by simp [sbPath_loop]) (by simp [sbPath_loop]) hclose hwF0
    -- Bound |k - h| ≤ Dn * log(2 + j)
    obtain ⟨a, b, ha, hb, hab⟩ := hcnt (T j : ℝ) hTj_pos.le
    have hma : mF = a := sbNum_unique hmF ha
    have hmb : mZ = b := sbNum_unique hmZ hb
    refine ⟨2 * (mF : ℤ) + (m0F : ℤ), 2 * (mZ : ℤ) + (m0Z : ℤ), hwFM, hwZ, ?_⟩
    have hlog_ge1 : 1 ≤ Real.log (2 + (j : ℝ)) := log_two_add_ge_one hj1
    have hlog_T : Real.log (2 + (T j : ℝ)) ≤ 2 * Real.log (2 + (j : ℝ)) := by
      have hTj_lt : (T j : ℝ) < (j : ℝ) + 1 := by exact_mod_cast hT2 j
      have hsq : 2 + (T j : ℝ) ≤ (2 + (j : ℝ)) ^ 2 := by
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        nlinarith
      calc Real.log (2 + (T j : ℝ)) ≤ Real.log ((2 + (j : ℝ)) ^ 2) :=
            Real.log_le_log (by linarith) hsq
        _ = 2 * Real.log (2 + (j : ℝ)) := by rw [Real.log_pow]; ring
    have hab' : |(mF : ℝ) - (mZ : ℝ)| ≤ 2 * D * Real.log (2 + (j : ℝ)) := by
      rw [hma, hmb]
      exact hab.trans (by
        have := mul_le_mul_of_nonneg_left hlog_T (by linarith : 0 ≤ D)
        linarith)
    have hdiff_eq : ((2 * (mF : ℤ) + (m0F : ℤ) : ℤ) : ℝ) - ((2 * (mZ : ℤ) + (m0Z : ℤ) : ℤ) : ℝ) =
        2 * ((mF : ℝ) - (mZ : ℝ)) + ((m0F : ℝ) - (m0Z : ℝ)) := by push_cast; ring
    rw [hdiff_eq]
    have habs_m : |(m0F : ℝ) - (m0Z : ℝ)| ≤ (m0F : ℝ) + (m0Z : ℝ) := by
      have h1 : 0 ≤ (m0F : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ (m0Z : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    have htri := abs_add_le (2 * ((mF : ℝ) - (mZ : ℝ))) ((m0F : ℝ) - (m0Z : ℝ))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    calc |2 * ((mF : ℝ) - (mZ : ℝ)) + ((m0F : ℝ) - (m0Z : ℝ))|
        ≤ 2 * |(mF : ℝ) - (mZ : ℝ)| + |(m0F : ℝ) - (m0Z : ℝ)| := htri
      _ ≤ 2 * (2 * D * Real.log (2 + (j : ℝ))) + ((m0F : ℝ) + (m0Z : ℝ)) := by linarith
      _ ≤ (4 * D + (m0F : ℝ) + (m0Z : ℝ)) * Real.log (2 + (j : ℝ)) := by
          have : 0 ≤ (m0F : ℝ) + (m0Z : ℝ) := by positivity
          nlinarith
      _ ≤ (Dn : ℝ) * Real.log (2 + (j : ℝ)) :=
          mul_le_mul_of_nonneg_right hDn_ge (by linarith)

private lemma sb3_backward_count_all (hRH : RiemannHypothesis)
    (P : ℕ → Bool) (θq : ℚ) (Dn : ℕ) (T : ℕ → ℚ) (m0F m0Z : ℕ)
    (hθ0 : (0 : ℝ) < (θq : ℝ)) (hθ1 : (θq : ℝ) < 1 / 4)
    (hTr : ∀ j : ℕ, 1 ≤ j → (j : ℚ) < T j ∧ T j < (j : ℚ) + 1)
    (hFan : AnalyticOnNhd ℂ (sbF P 0) {s : ℂ | (θq : ℝ) < s.re})
    (hcrit : ∀ s : ℂ, (θq : ℝ) < s.re → sbF P 0 s = 0 → s.re = 1 / 2)
    (hcnt_Tj : ∀ j : ℕ, 1 ≤ j →
      ∃ a b : ℕ, sbNum (sbF P 0) (θq : ℝ) (T j : ℝ) a ∧ sbNum sbZ (θq : ℝ) (T j : ℝ) b ∧
        |(a : ℝ) - (b : ℝ)| ≤ ((Dn : ℝ) * Real.log (2 + (j : ℝ)) + (m0F : ℝ) + (m0Z : ℝ)) / 2) :
    ∃ D_out : ℝ, 1 ≤ D_out ∧
      ∀ t : ℝ, 0 ≤ t → ∃ a b : ℕ, sbNum (sbF P 0) (θq : ℝ) t a ∧ sbNum sbZ (θq : ℝ) t b ∧
        |(a : ℝ) - (b : ℝ)| ≤ D_out * Real.log (2 + t) := by
  let U : Set ℂ := {s : ℂ | (θq : ℝ) < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro x hx y hy a b ha hb hab
      simp only [U, Set.mem_ofPred_eq] at hx hy ⊢
      have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
      rw [hre]
      have hc : a * (θq : ℝ) + b * (θq : ℝ) = (θq : ℝ) := by linear_combination (θq : ℝ) * hab
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this; linarith
      · nlinarith
    exact hconv.isPreconnected
  obtain ⟨Cz, hCz_pos, HCz⟩ := sbNum_sbZ_diff_le hRH hθ0
  obtain ⟨a₁, b₁, ha₁, hb₁, _⟩ := hcnt_Tj 1 le_rfl
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let D_out : ℝ := max 1 (((a₁ : ℝ) + (b₁ : ℝ)) / Real.log 2 + (Dn : ℝ) +
    ((m0F : ℝ) + (m0Z : ℝ)) / Real.log 2 + 2 * Cz)
  have hD_out1 : 1 ≤ D_out := le_max_left _ _
  refine ⟨D_out, hD_out1, ?_⟩
  intro t ht
  obtain ⟨a, ha⟩ := exists_sbNum_of_crit hUo hUc hFan
    ⟨1, by simp [U]; linarith, by simp [sbF_zero_one]⟩ (by linarith)
    (fun s hs => hs) hcrit t ht
  obtain ⟨b, hb⟩ := exists_sbNum_sbZ hRH hθ0 (by linarith) t ht
  refine ⟨a, b, ha, hb, ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log (2 + t) := Real.log_le_log (by norm_num) (by linarith)
  have hlog_pos : 0 < Real.log (2 + t) := hlog2_pos.trans_le hlog_ge
  by_cases ht1 : t ≤ (T 1 : ℝ)
  · have ha_le : a ≤ a₁ := sbNum_mono ht1 ha ha₁
    have hb_le : b ≤ b₁ := sbNum_mono ht1 hb hb₁
    have habs : |(a : ℝ) - (b : ℝ)| ≤ (a₁ : ℝ) + (b₁ : ℝ) := by
      have h1 : (a : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha_le
      have h2 : (b : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hb_le
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
    have hD_ge : ((a₁ : ℝ) + (b₁ : ℝ)) / Real.log 2 ≤ D_out := by
      refine le_trans ?_ (le_max_right _ _)
      have : 0 ≤ (Dn : ℝ) + ((m0F : ℝ) + (m0Z : ℝ)) / Real.log 2 + 2 * Cz := by positivity
      linarith
    calc |(a : ℝ) - (b : ℝ)| ≤ (a₁ : ℝ) + (b₁ : ℝ) := habs
      _ = (((a₁ : ℝ) + (b₁ : ℝ)) / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ D_out * Real.log (2 + t) := mul_le_mul hD_ge hlog_ge hlog2_pos.le (by linarith)
  · have ht_gt : (T 1 : ℝ) < t := not_le.mp ht1
    have hT1_gt1 : (1 : ℝ) < (T 1 : ℝ) := by exact_mod_cast (hTr 1 le_rfl).1
    obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = ⌊t⌋₊ := ⟨⌊t⌋₊, rfl⟩
    have hn1 : 1 ≤ n := by
      have : (1 : ℝ) ≤ t := by linarith
      rw [hn_def]
      exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr this).ne'
    have hn_le_t : (n : ℝ) ≤ t := by rw [hn_def]; exact Nat.floor_le ht
    have ht_lt_n1 : t < (n : ℝ) + 1 := by rw [hn_def]; exact Nat.lt_floor_add_one t
    have hex_j : ∃ j : ℕ, 1 ≤ j ∧ (T j : ℝ) ≤ t ∧ t ≤ (T (j + 1) : ℝ) := by
      by_cases hTn : (T n : ℝ) ≤ t
      · refine ⟨n, hn1, hTn, ?_⟩
        have h1 : ((n + 1 : ℕ) : ℝ) < (T (n + 1) : ℝ) := by exact_mod_cast (hTr (n + 1) (by omega)).1
        push_cast at h1
        linarith
      · have hn2 : 2 ≤ n := by
          by_contra hlt
          have hn_eq : n = 1 := by omega
          rw [hn_eq] at hTn
          exact hTn ht_gt.le
        have hsub1 : n - 1 + 1 = n := by omega
        refine ⟨n - 1, by omega, ?_, by rw [hsub1]; exact (not_le.mp hTn).le⟩
        have h1 : (T (n - 1) : ℝ) < ((n - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (hTr (n - 1) (by omega)).2
        have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hsub1
        rw [hcast] at h1
        linarith
    obtain ⟨j, hj1, hTj_le, ht_le_Tj1⟩ := hex_j
    obtain ⟨aj, bj, haj, hbj, hdiff_j⟩ := hcnt_Tj j hj1
    obtain ⟨aj1, bj1, haj1, hbj1, hdiff_j1⟩ := hcnt_Tj (j + 1) (by omega)
    have ha_lo : (aj : ℝ) ≤ (a : ℝ) := by exact_mod_cast sbNum_mono hTj_le haj ha
    have ha_hi : (a : ℝ) ≤ (aj1 : ℝ) := by exact_mod_cast sbNum_mono ht_le_Tj1 ha haj1
    have hb_lo : (bj : ℝ) ≤ (b : ℝ) := by exact_mod_cast sbNum_mono hTj_le hbj hb
    have hb_hi : (b : ℝ) ≤ (bj1 : ℝ) := by exact_mod_cast sbNum_mono ht_le_Tj1 hb hbj1
    have hTj_gt : (j : ℝ) < (T j : ℝ) := by exact_mod_cast (hTr j hj1).1
    have hTj1_lt : (T (j + 1) : ℝ) < ((j + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (hTr (j + 1) (by omega)).2
    push_cast at hTj1_lt
    have hTj_nn : (0 : ℝ) ≤ (T j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hstep_b : (bj1 : ℝ) - (bj : ℝ) ≤ Cz * Real.log ((T (j + 1) : ℝ) + 2) :=
      HCz hTj_nn (hTj_le.trans ht_le_Tj1) (by linarith) hbj hbj1
    have hlog_j1 : Real.log (2 + ((j + 1 : ℕ) : ℝ)) ≤ 2 * Real.log (2 + t) := by
      push_cast
      have hsq : 2 + ((j : ℝ) + 1) ≤ (2 + t) ^ 2 := by nlinarith
      calc Real.log (2 + ((j : ℝ) + 1)) ≤ Real.log ((2 + t) ^ 2) :=
            Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) j]) hsq
        _ = 2 * Real.log (2 + t) := by rw [Real.log_pow]; ring
    have hlog_j : Real.log (2 + (j : ℝ)) ≤ 2 * Real.log (2 + t) := by
      have h1 : Real.log (2 + (j : ℝ)) ≤ Real.log (2 + ((j + 1 : ℕ) : ℝ)) := by
        apply Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) j])
        push_cast; linarith
      exact h1.trans hlog_j1
    have hlog_Tj1 : Real.log ((T (j + 1) : ℝ) + 2) ≤ 2 * Real.log (2 + t) := by
      have hsq : (T (j + 1) : ℝ) + 2 ≤ (2 + t) ^ 2 := by nlinarith
      calc Real.log ((T (j + 1) : ℝ) + 2) ≤ Real.log ((2 + t) ^ 2) :=
            Real.log_le_log (by linarith) hsq
        _ = 2 * Real.log (2 + t) := by rw [Real.log_pow]; ring
    have hstep_b' : (bj1 : ℝ) - (bj : ℝ) ≤ 2 * Cz * Real.log (2 + t) :=
      hstep_b.trans (by
        have := mul_le_mul_of_nonneg_left hlog_Tj1 hCz_pos.le
        linarith)
    have hm_bd : ((m0F : ℝ) + (m0Z : ℝ)) / 2 ≤ (((m0F : ℝ) + (m0Z : ℝ)) / Real.log 2) * Real.log (2 + t) := by
      have hnn : 0 ≤ (m0F : ℝ) + (m0Z : ℝ) := by positivity
      calc ((m0F : ℝ) + (m0Z : ℝ)) / 2
          ≤ (m0F : ℝ) + (m0Z : ℝ) := by linarith
        _ = (((m0F : ℝ) + (m0Z : ℝ)) / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (((m0F : ℝ) + (m0Z : ℝ)) / Real.log 2) * Real.log (2 + t) :=
            mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    have hdj_bd : |(aj : ℝ) - (bj : ℝ)| ≤
        ((Dn : ℝ) + ((m0F : ℝ) + (m0Z : ℝ)) / Real.log 2) * Real.log (2 + t) := by
      have h1 : (Dn : ℝ) * Real.log (2 + (j : ℝ)) / 2 ≤ (Dn : ℝ) * Real.log (2 + t) := by
        have := mul_le_mul_of_nonneg_left hlog_j (Nat.cast_nonneg (α := ℝ) Dn)
        linarith
      linarith
    have hdj1_bd : |(aj1 : ℝ) - (bj1 : ℝ)| ≤
        ((Dn : ℝ) + ((m0F : ℝ) + (m0Z : ℝ)) / Real.log 2) * Real.log (2 + t) := by
      have h1 : (Dn : ℝ) * Real.log (2 + ((j + 1 : ℕ) : ℝ)) / 2 ≤ (Dn : ℝ) * Real.log (2 + t) := by
        have := mul_le_mul_of_nonneg_left hlog_j1 (Nat.cast_nonneg (α := ℝ) Dn)
        linarith
      linarith
    have hD_ge : (Dn : ℝ) + ((m0F : ℝ) + (m0Z : ℝ)) / Real.log 2 + 2 * Cz ≤ D_out := by
      refine le_trans ?_ (le_max_right _ _)
      have : 0 ≤ ((a₁ : ℝ) + (b₁ : ℝ)) / Real.log 2 := by positivity
      linarith
    have hbound_tot : |(a : ℝ) - (b : ℝ)| ≤
        ((Dn : ℝ) + ((m0F : ℝ) + (m0Z : ℝ)) / Real.log 2 + 2 * Cz) * Real.log (2 + t) := by
      rw [abs_le]
      have hj_abs := abs_le.mp hdj_bd
      have hj1_abs := abs_le.mp hdj1_bd
      constructor <;> linarith
    exact hbound_tot.trans (mul_le_mul_of_nonneg_right hD_ge hlog_pos.le)

private lemma sb3_backward (hRH : RiemannHypothesis)
    (θq : ℚ) (Cn Dn : ℕ) (T r : ℕ → ℚ) (N : ℕ → ℕ)
    (hvalid : sbValid θq Cn Dn T r) (hN_mono : StrictMono N) (hN1 : 3 ≤ N 1)
    (hJ : ∀ J : ℕ, 1 ≤ J → ∃ (Q : ℕ → Bool) (M : ℕ), N J ≤ M ∧
      (∀ x : ℝ, 1 ≤ x → x ≤ (M : ℝ) → |sbA Q x - x| ≤ (Cn : ℝ) * x ^ (θq : ℝ)) ∧
      ∀ j ∈ Finset.Icc 1 J, (j : ℝ) < sbR Q (N j) ∧
        sbTail M θq Cn j (T j) ≤ (r j : ℝ) ∧ sbTest Q M θq Dn j (T j) (r j) 2) :
    ∃ (P : ℕ → Bool) (θ C D : ℝ), 0 < θ ∧ θ < 1 / 4 ∧ 1 ≤ C ∧ 1 ≤ D ∧
      (∀ x : ℝ, 1 ≤ x → |sbA P x - x| ≤ C * x ^ θ) ∧
      (∀ s : ℂ, θ < s.re → sbF P 0 s = 0 → s.re = 1 / 2) ∧
      (∀ t : ℝ, 0 ≤ t → ∃ a b : ℕ, sbNum (sbF P 0) θ t a ∧ sbNum sbZ θ t b ∧
        |(a : ℝ) - (b : ℝ)| ≤ D * Real.log (2 + t)) ∧
      (∀ j : ℕ, ∃ M : ℕ, j + 3 ≤ M ∧ (j : ℝ) < sbR P M) := by
  obtain ⟨hθq0, hθq1, hCn1, hDn1, hTr⟩ := hvalid
  have hθ0 : (0 : ℝ) < (θq : ℝ) := by exact_mod_cast hθq0
  have hθ1 : (θq : ℝ) < 1 / 4 := by
    have h4 : (θq : ℝ) < ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast hθq1
    simpa using h4
  have hC1 : (1 : ℝ) ≤ (Cn : ℝ) := by exact_mod_cast hCn1
  have hN_ge := strictMono_nat_add_two hN_mono hN1
  have hseq_ex : ∀ k : ℕ, ∃ (Q : ℕ → Bool) (M : ℕ), N (k + 1) ≤ M ∧
      (∀ x : ℝ, 1 ≤ x → x ≤ (M : ℝ) → |sbA Q x - x| ≤ (Cn : ℝ) * x ^ (θq : ℝ)) ∧
      ∀ j ∈ Finset.Icc 1 (k + 1), (j : ℝ) < sbR Q (N j) ∧
        sbTail M θq Cn j (T j) ≤ (r j : ℝ) ∧ sbTest Q M θq Dn j (T j) (r j) 2 :=
    fun k => hJ (k + 1) (Nat.succ_pos k)
  choose Pseq Mseq hMseq_ge hMseq_A hMseq_test using hseq_ex
  obtain ⟨P, φ, hφ_mono, hφ_agree⟩ := exists_subseq_agree_bool Pseq
  have hφ_ge : ∀ k : ℕ, k ≤ φ k := hφ_mono.id_le
  -- Global counting bound for P
  have hA : ∀ x : ℝ, 1 ≤ x → |sbA P x - x| ≤ (Cn : ℝ) * x ^ (θq : ℝ) := by
    intro x hx
    let k : ℕ := ⌈x⌉₊
    have hxk : x ≤ (k : ℝ) := Nat.le_ceil x
    have hk_le_M : k ≤ Mseq (φ k) := by
      have h1 : k ≤ φ k := hφ_ge k
      have h2 : φ k + 3 ≤ N (φ k + 1) := hN_ge (φ k + 1) (Nat.succ_pos _)
      have h3 := hMseq_ge (φ k)
      omega
    have hA_eq : sbA P x = sbA (Pseq (φ k)) x :=
      sbA_eq_of_agree (fun n hn => (hφ_agree k n hn).symm) hxk
    rw [hA_eq]
    exact hMseq_A (φ k) x hx (hxk.trans (Nat.cast_le.mpr hk_le_M))
  -- Analyticity and nonvanishing in Re s > 1
  have hSB1 := sbF_from_SB1 hC1 hθ0 hθ1 hA
  -- Key approximation at each level j ≥ 1
  have hlevel : ∀ j : ℕ, 1 ≤ j →
      let σ := (θq : ℝ) + (1 / 2 - (θq : ℝ)) / ((j : ℝ) + 1)
      let p := sbPath σ (T j : ℝ)
      (∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → |s.im| ≤ (T j : ℝ) →
        (1 / (j : ℝ) ≤ |s.re - 1 / 2| ∨ s ∈ p '' Set.Icc 0 1) →
        (3 / 2 : ℝ) * (r j : ℝ) ≤ ‖sbF P 0 s‖) ∧
      ∃ k h : ℤ, sbWind (sbF P 0 ∘ p) k ∧ sbWind (sbZ ∘ p) h ∧
        |(k : ℝ) - (h : ℝ)| ≤ (Dn : ℝ) * Real.log (2 + (j : ℝ)) := by
    intro j hj
    have hTj_pos : (0 : ℝ) < (T j : ℝ) := by
      have : (j : ℝ) < (T j : ℝ) := by exact_mod_cast (hTr j hj).1
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hrj_pos : (0 : ℝ) < (r j : ℝ) := by exact_mod_cast (hTr j hj).2.2
    obtain ⟨M₀, hM₀1, hM₀_tail⟩ := exists_M_sbTail_le (θ := (θq : ℝ)) (C := Cn) (j := j)
      (T := (T j : ℝ)) hθ1 (div_pos hrj_pos (by norm_num : (0 : ℝ) < 4))
    let k : ℕ := max j M₀
    have hk_j : j ≤ k := le_max_left _ _
    have hk_M₀ : M₀ ≤ k := le_max_right _ _
    have hφk_ge : k ≤ φ k := hφ_ge k
    have hj_mem : j ∈ Finset.Icc 1 (φ k + 1) := Finset.mem_Icc.mpr ⟨hj, by omega⟩
    have htest := (hMseq_test (φ k) j hj_mem).2.2
    have hM₀_le_M : M₀ ≤ Mseq (φ k) := by
      have h1 : φ k + 3 ≤ N (φ k + 1) := hN_ge (φ k + 1) (Nat.succ_pos _)
      have h2 := hMseq_ge (φ k)
      omega
    have hM_ge1 : 1 ≤ Mseq (φ k) := by omega
    have hagree_M₀ : ∀ n ≤ M₀, P n = Pseq (φ k) n := fun n hn =>
      (hφ_agree k n (hn.trans hk_M₀)).symm
    have htail_M₀ : sbTail M₀ (θq : ℝ) Cn j (T j : ℝ) ≤ (r j : ℝ) / 4 :=
      hM₀_tail M₀ le_rfl
    let σ : ℝ := (θq : ℝ) + (1 / 2 - (θq : ℝ)) / ((j : ℝ) + 1)
    let p := sbPath σ (T j : ℝ)
    have hdiff_half : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → |s.im| ≤ (T j : ℝ) →
        ‖sbF P 0 s - sbF (Pseq (φ k)) (Mseq (φ k)) s‖ ≤ (r j : ℝ) / 2 := by
      intro s h1 h2 h3
      have hd1 : ‖sbF P 0 s - sbF P M₀ s‖ ≤ (r j : ℝ) / 4 :=
        (sbF_tail_bound hθ0 hθ1 hCn1 hM₀1 hTj_pos.le hA h1 h2 h3).trans htail_M₀
      have heq_M₀ : sbF P M₀ s = sbF (Pseq (φ k)) M₀ s := sbF_eq_of_agree hM₀1 hagree_M₀ s
      have hd2 : ‖sbF (Pseq (φ k)) (Mseq (φ k)) s - sbF (Pseq (φ k)) M₀ s‖ ≤ (r j : ℝ) / 4 :=
        (sbF_segment_tail_bound hθ0 hθ1 hM₀1 hM₀_le_M hTj_pos.le (hMseq_A (φ k)) h1 h2 h3).trans htail_M₀
      have hsplit : sbF P 0 s - sbF (Pseq (φ k)) (Mseq (φ k)) s =
          (sbF P 0 s - sbF P M₀ s) - (sbF (Pseq (φ k)) (Mseq (φ k)) s - sbF (Pseq (φ k)) M₀ s) := by
        rw [heq_M₀]; ring
      rw [hsplit]
      exact (norm_sub_le _ _).trans (by linarith)
    constructor
    · intro s h1 h2 h3 h4
      have hFM_ge : 2 * (r j : ℝ) ≤ ‖sbF (Pseq (φ k)) (Mseq (φ k)) s‖ := htest.1 s h1 h2 h3 h4
      have hdiff := hdiff_half s h1 h2 h3
      have htri := norm_add_le (sbF (Pseq (φ k)) (Mseq (φ k)) s - sbF P 0 s) (sbF P 0 s)
      rw [sub_add_cancel, norm_sub_rev] at htri
      linarith
    · obtain ⟨kw, hw, hwk, hwh, hkh⟩ := htest.2
      have hσ_gt : (θq : ℝ) < σ := by
        dsimp only [σ]
        have : (0 : ℝ) < (1 / 2 - (θq : ℝ)) / ((j : ℝ) + 1) := div_pos (by linarith) (by positivity)
        linarith
      have hσ_le2 : σ ≤ 2 := by
        dsimp only [σ]
        have : (1 / 2 - (θq : ℝ)) / ((j : ℝ) + 1) ≤ 1 / 2 - (θq : ℝ) :=
          div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])
        linarith
      have hFM_cont : ContinuousOn (sbF (Pseq (φ k)) (Mseq (φ k)) ∘ p) (Set.Icc 0 1) :=
        ((continuous_sbF_of_pos (Pseq (φ k)) hM_ge1).comp (sbPath_continuous σ (T j : ℝ))).continuousOn
      have hF0_cont : ContinuousOn (sbF P 0 ∘ p) (Set.Icc 0 1) :=
        hSB1.1.continuousOn.comp (sbPath_continuous σ (T j : ℝ)).continuousOn fun t _ => by
          have hm := sbPath_mem_rect hσ_le2 hTj_pos.le t
          exact hσ_gt.trans_le hm.1
      have hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖sbF P 0 (p t) - sbF (Pseq (φ k)) (Mseq (φ k)) (p t)‖ <
          ‖sbF (Pseq (φ k)) (Mseq (φ k)) (p t)‖ := by
        intro t ht
        have hm := sbPath_mem_rect hσ_le2 hTj_pos.le t
        have hdiff := hdiff_half (p t) hm.1 hm.2.1 hm.2.2
        have hFM_ge := htest.1 (p t) hm.1 hm.2.1 hm.2.2 (Or.inr ⟨t, ht, rfl⟩)
        linarith
      have hwF0 := sbWind_rouche hFM_cont hF0_cont
        (by simp [p, sbPath_loop]) (by simp [p, sbPath_loop]) hclose hwk
      exact ⟨kw, hw, hwF0, hwh, hkh⟩
  -- Critical line condition for sbF P 0
  have hcrit : ∀ s : ℂ, (θq : ℝ) < s.re → sbF P 0 s = 0 → s.re = 1 / 2 := by
    intro s hs hF0
    by_contra hne
    have hs_le1 : s.re ≤ 1 := by
      by_contra hgt
      exact hSB1.2.1 s (not_le.mp hgt) hF0
    have hdist_pos : 0 < |s.re - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let j : ℕ := max 1 (max ⌈|s.im|⌉₊ (max ⌈(1 / 2 - (θq : ℝ)) / (s.re - (θq : ℝ))⌉₊ ⌈1 / |s.re - 1 / 2|⌉₊))
    have hj1 : 1 ≤ j := le_max_left _ _
    have him_le : |s.im| ≤ (T j : ℝ) := by
      have h1 : |s.im| ≤ (j : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((le_max_left _ _).trans (le_max_right _ _)))
      have h2 : (j : ℝ) < (T j : ℝ) := by exact_mod_cast (hTr j hj1).1
      linarith
    have hσ_le : (θq : ℝ) + (1 / 2 - (θq : ℝ)) / ((j : ℝ) + 1) ≤ s.re := by
      have h1 : (1 / 2 - (θq : ℝ)) / (s.re - (θq : ℝ)) ≤ (j : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
      have h2 : (1 / 2 - (θq : ℝ)) / (s.re - (θq : ℝ)) ≤ (j : ℝ) + 1 := by linarith
      have h3 : 1 / 2 - (θq : ℝ) ≤ (s.re - (θq : ℝ)) * ((j : ℝ) + 1) := by
        have := (div_le_iff₀ (show 0 < s.re - (θq : ℝ) by linarith)).mp h2
        linarith
      have h4 : (1 / 2 - (θq : ℝ)) / ((j : ℝ) + 1) ≤ s.re - (θq : ℝ) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    have h1j_le : 1 / (j : ℝ) ≤ |s.re - 1 / 2| := by
      have h1 : 1 / |s.re - 1 / 2| ≤ (j : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
      rw [div_le_iff₀ hj_pos]
      have := (div_le_iff₀ hdist_pos).mp h1
      linarith
    have hge := (hlevel j hj1).1 s hσ_le (by linarith) him_le (Or.inl h1j_le)
    have hrpos : (0 : ℝ) < (r j : ℝ) := by exact_mod_cast (hTr j hj1).2.2
    rw [hF0, norm_zero] at hge
    linarith
  -- Zero count comparison at T j for all j ≥ 1
  let U : Set ℂ := {s : ℂ | (θq : ℝ) < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro x hx y hy a b ha hb hab
      simp only [U, Set.mem_ofPred_eq] at hx hy ⊢
      have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
      rw [hre]
      have hc : a * (θq : ℝ) + b * (θq : ℝ) = (θq : ℝ) := by linear_combination (θq : ℝ) * hab
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this; linarith
      · nlinarith
    exact hconv.isPreconnected
  have hUconj : ∀ s ∈ U, conj s ∈ U := fun s hs => by simpa [U] using hs
  let m0F : ℕ := analyticOrderNatAt (sbF P 0) (1 / 2 : ℂ)
  let m0Z : ℕ := analyticOrderNatAt sbZ (1 / 2 : ℂ)
  have hcnt_Tj : ∀ j : ℕ, 1 ≤ j →
      ∃ a b : ℕ, sbNum (sbF P 0) (θq : ℝ) (T j : ℝ) a ∧ sbNum sbZ (θq : ℝ) (T j : ℝ) b ∧
        |(a : ℝ) - (b : ℝ)| ≤ ((Dn : ℝ) * Real.log (2 + (j : ℝ)) + (m0F : ℝ) + (m0Z : ℝ)) / 2 := by
    intro j hj
    let σ : ℝ := (θq : ℝ) + (1 / 2 - (θq : ℝ)) / ((j : ℝ) + 1)
    have hTj_pos : (0 : ℝ) < (T j : ℝ) := by
      have : (j : ℝ) < (T j : ℝ) := by exact_mod_cast (hTr j hj).1
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hσ_gt : (θq : ℝ) < σ := by
      dsimp only [σ]
      have : (0 : ℝ) < (1 / 2 - (θq : ℝ)) / ((j : ℝ) + 1) := div_pos (by linarith) (by positivity)
      linarith
    have hσ_half : σ < 1 / 2 := by
      dsimp only [σ]
      have h2 : (2 : ℝ) ≤ (j : ℝ) + 1 := by
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        linarith
      have hdiv : (1 / 2 - (θq : ℝ)) / ((j : ℝ) + 1) < 1 / 2 - (θq : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    have hRU : {s : ℂ | σ ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ (T j : ℝ)} ⊆ U :=
      fun s hs => hσ_gt.trans_le hs.1
    obtain ⟨hbd, kw, hw, hwk, hwh, hkh⟩ := hlevel j hj
    have hbdryF : ∀ t ∈ Set.Icc (0 : ℝ) 1, sbF P 0 (sbPath σ (T j : ℝ) t) ≠ 0 := by
      intro t ht
      obtain ⟨u, _, he, _⟩ := hwk
      have h1 : Complex.exp (u t) = sbF P 0 (sbPath σ (T j : ℝ) t) := he t ht
      rw [← h1]
      exact Complex.exp_ne_zero (u t)
    have hbdryZ : ∀ t ∈ Set.Icc (0 : ℝ) 1, sbZ (sbPath σ (T j : ℝ) t) ≠ 0 := by
      intro t ht
      obtain ⟨u, _, he, _⟩ := hwh
      have h1 : Complex.exp (u t) = sbZ (sbPath σ (T j : ℝ) t) := he t ht
      rw [← h1]
      exact Complex.exp_ne_zero (u t)
    obtain ⟨a, ha, hwa⟩ := argument_principle_rect_symm hUo hUc hUconj hSB1.1
      (fun _ _ => sbF_zero_conj) ⟨1, by simp [U]; linarith, by simp [sbF_zero_one]⟩
      hσ_gt hσ_half hTj_pos hRU hcrit hbdryF
    obtain ⟨b, hb, hwb⟩ := argument_principle_rect_symm isOpen_univ isPreconnected_univ
      (fun _ _ => Set.mem_univ _) analyticOnNhd_sbZ (fun s _ => sbZ_conj s)
      ⟨1, Set.mem_univ _, by simp [sbZ_one]⟩ hσ_gt hσ_half hTj_pos
      (fun _ _ => Set.mem_univ _) (fun s hs hz => sbZ_zero_re_half hRH (hθ0.trans hs) hz) hbdryZ
    have hk_eq : kw = 2 * (a : ℤ) + (m0F : ℤ) := sbWind_unique hwk hwa
    have hh_eq : hw = 2 * (b : ℤ) + (m0Z : ℤ) := sbWind_unique hwh hwb
    refine ⟨a, b, ha, hb, ?_⟩
    have halg : 2 * ((a : ℝ) - (b : ℝ)) = ((kw : ℝ) - (hw : ℝ)) - ((m0F : ℝ) - (m0Z : ℝ)) := by
      rw [hk_eq, hh_eq]; push_cast; ring
    have htri : |2 * ((a : ℝ) - (b : ℝ))| ≤ |(kw : ℝ) - (hw : ℝ)| + |(m0F : ℝ) - (m0Z : ℝ)| := by
      rw [halg]; exact abs_sub _ _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    have habs_m : |(m0F : ℝ) - (m0Z : ℝ)| ≤ (m0F : ℝ) + (m0Z : ℝ) := by
      have h1 : 0 ≤ (m0F : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ (m0Z : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    linarith
  obtain ⟨D_out, hD_out1, hcnt_all⟩ := sb3_backward_count_all hRH P θq Dn T m0F m0Z hθ0 hθ1
    (fun j hj => ⟨(hTr j hj).1, (hTr j hj).2.1⟩) hSB1.1 hcrit hcnt_Tj
  -- Unbounded R P N
  have hR_out : ∀ j : ℕ, ∃ M : ℕ, j + 3 ≤ M ∧ (j : ℝ) < sbR P M := by
    intro j
    refine ⟨N (j + 1), hN_ge (j + 1) (Nat.succ_pos j), ?_⟩
    let k : ℕ := max (j + 1) (N (j + 1))
    have hj_mem : j + 1 ∈ Finset.Icc 1 (φ k + 1) := by
      have h1 : j + 1 ≤ k := le_max_left _ _
      have h2 : k ≤ φ k := hφ_ge k
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by omega⟩
    have hR_gt : ((j + 1 : ℕ) : ℝ) < sbR (Pseq (φ k)) (N (j + 1)) :=
      (hMseq_test (φ k) (j + 1) hj_mem).1
    have hR_eq : sbR P (N (j + 1)) = sbR (Pseq (φ k)) (N (j + 1)) :=
      sbR_eq_of_agree fun n hn => (hφ_agree k n (hn.trans (le_max_right _ _))).symm
    rw [hR_eq]
    have hlt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact hlt.trans hR_gt
  exact ⟨P, (θq : ℝ), (Cn : ℝ), D_out, hθ0, hθ1, hC1, hD_out1, hA, hcrit, hcnt_all, hR_out⟩

theorem Conjectures.TriangleLogSaving.SB3 : (RiemannHypothesis →
let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let L : (ℕ → Bool) → ℕ → ℝ := fun P n =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
let S : (ℕ → ℝ) → ℕ → ℝ := fun f N =>
  ∑ a ∈ Finset.Icc 1 N, (f a-1) * ∑ b ∈ Finset.Icc 1 (N-a), (f b-1)
let R : (ℕ → Bool) → ℕ → ℝ := fun P N =>
  |S (L P) N - S (fun n => ArithmeticFunction.vonMangoldt n) N| / ((N:ℝ)*Real.log N^2)
let f : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
let F : (ℕ → Bool) → ℕ → ℂ → ℂ := fun P M s => s+s*(s-1)*
  ∫ x in Set.Ici (1:ℝ), if M = 0 ∨ x ≤ (M:ℝ) then f P s x else 0
let wind : (ℝ → ℂ) → ℤ → Prop := fun h k =>
  ∃ u : ℝ → ℂ, ContinuousOn u (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, Complex.exp (u t) = h t) ∧
    u 1 - u 0 = 2*(Real.pi:ℂ)*Complex.I*(k:ℂ)
let Z : ℂ → ℂ := fun s => if s = 1 then 1 else (s-1)*riemannZeta s
let test : (ℕ → Bool) → ℕ → ℝ → ℕ → ℕ → ℝ → ℝ → ℝ → Prop := fun P M θ D j T r b =>
  let σ := θ+(1/2-θ)/((j:ℝ)+1)
  let p : ℝ → ℂ := fun t =>
    let x := σ+(2-σ)*max 0 (min 1 (min (4*t) (3-4*t)))
    let y := -T+2*T*max 0 (min 1 (min (4*t-1) (4-4*t)))
    (x:ℂ)+(y:ℂ)*Complex.I
  let J := Set.Icc (0:ℝ) 1
  (∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
    (1/(j:ℝ) ≤ |s.re-1/2| ∨ s ∈ p '' J) → b*r ≤ ‖F P M s‖) ∧
  ∃ k h : ℤ, wind (F P M ∘ p) k ∧ wind (Z ∘ p) h ∧
    |(k:ℝ)-(h:ℝ)| ≤ (D:ℝ)*Real.log (2+(j:ℝ))
let tail : ℕ → ℝ → ℕ → ℕ → ℝ → ℝ := fun M θ C j T =>
  let u := (1/2-θ)/((j:ℝ)+1)
  (C:ℝ)*(2+T)^2*(M:ℝ)^(-u)/u
let valid : ℚ → ℕ → ℕ → (ℕ → ℚ) → (ℕ → ℚ) → Prop := fun θ C D T r =>
  0 < θ ∧ θ < 1/4 ∧ 1 ≤ C ∧ 1 ≤ D ∧
  ∀ j : ℕ, 1 ≤ j → (j:ℚ) < T j ∧ T j < (j:ℚ)+1 ∧ 0 < r j
let num : (ℂ → ℂ) → ℝ → ℝ → ℕ → Prop := fun H θ t m =>
  ∃ B : Finset ℂ, (∀ s : ℂ, s ∈ B ↔ θ < s.re ∧ 0 < s.im ∧ s.im ≤ t ∧ H s = 0) ∧
    m = ∑ s ∈ B, analyticOrderNatAt H s
(∃ (P : ℕ → Bool) (θ C D : ℝ), 0 < θ ∧ θ < 1/4 ∧ 1 ≤ C ∧ 1 ≤ D ∧
  (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ C*x^θ) ∧
  (∀ s : ℂ, θ < s.re → F P 0 s = 0 → s.re = 1/2) ∧
  (∀ t : ℝ, 0 ≤ t → ∃ a b : ℕ, num (F P 0) θ t a ∧ num Z θ t b ∧
    |(a:ℝ)-(b:ℝ)| ≤ D*Real.log (2+t)) ∧
  (∀ j : ℕ, ∃ N : ℕ, j+3 ≤ N ∧ (j:ℝ) < R P N)) ↔
(∃ (θ : ℚ) (C D : ℕ) (T r : ℕ → ℚ) (N : ℕ → ℕ), valid θ C D T r ∧ StrictMono N ∧ 3 ≤ N 1 ∧
  ∀ J : ℕ, 1 ≤ J → ∃ (P : ℕ → Bool) (M : ℕ), N J ≤ M ∧
    (∀ x : ℝ, 1 ≤ x → x ≤ (M:ℝ) → |A P x-x| ≤ (C:ℝ)*x^(θ:ℝ)) ∧
    ∀ j ∈ Finset.Icc 1 J, (j:ℝ) < R P (N j) ∧
      tail M θ C j (T j) ≤ (r j:ℝ) ∧ test P M θ D j (T j) (r j) 2)) := by
  intro hRH
  dsimp only
  constructor
  · rintro ⟨P, θ, C, D, hθ0, hθ1, hC, hD, hA, hcrit, hcnt, hR⟩
    exact sb3_forward hRH P θ C D hθ0 hθ1 hC hD hA hcrit hcnt hR
  · rintro ⟨θq, Cn, Dn, T, r, N, hvalid, hN_mono, hN1, hJ⟩
    exact sb3_backward hRH θq Cn Dn T r N hvalid hN_mono hN1 hJ
