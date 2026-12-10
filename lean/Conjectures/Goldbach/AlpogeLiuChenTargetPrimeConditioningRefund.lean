import Mathlib

namespace AlpogeLiuChenRefund

open Finset

noncomputable section

private lemma prod_one_add_le_exp {α : Type*} [DecidableEq α]
    (s : Finset α) (u : α → ℝ) (hu : ∀ x ∈ s, 0 ≤ u x) :
    (∏ x ∈ s, (1 + u x)) ≤ Real.exp (∑ x ∈ s, u x) := by
  revert hu
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a t ha ih hu
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
    have ha0 : 0 ≤ u a := hu a (Finset.mem_insert_self a t)
    have ht_hu : ∀ x ∈ t, 0 ≤ u x := fun x hx => hu x (Finset.mem_insert_of_mem hx)
    have h1 : 1 + u a ≤ Real.exp (u a) := by
      linarith [Real.add_one_le_exp (u a)]
    have h2 : (∏ x ∈ t, (1 + u x)) ≤ Real.exp (∑ x ∈ t, u x) := ih ht_hu
    have hprod_nn : 0 ≤ ∏ x ∈ t, (1 + u x) :=
      Finset.prod_nonneg (fun x hx => by linarith [ht_hu x hx])
    exact mul_le_mul h1 h2 hprod_nn (Real.exp_nonneg _)

private lemma prod_one_add_sub_one_le {α : Type*} [DecidableEq α]
    (s : Finset α) (u : α → ℝ) (hu : ∀ x ∈ s, 0 ≤ u x) :
    (∏ x ∈ s, (1 + u x)) - 1 ≤ Real.exp (∑ x ∈ s, u x) * (∑ x ∈ s, u x) := by
  revert hu
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a t ha ih hu
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ u a := hu a (Finset.mem_insert_self a t)
    have ht_hu : ∀ x ∈ t, 0 ≤ u x := fun x hx => hu x (Finset.mem_insert_of_mem hx)
    have h_sub : (∏ x ∈ t, (1 + u x)) - 1 ≤ Real.exp (∑ x ∈ t, u x) * (∑ x ∈ t, u x) :=
      ih ht_hu
    have h_exp : (∏ x ∈ t, (1 + u x)) ≤ Real.exp (∑ x ∈ t, u x) :=
      prod_one_add_le_exp t u ht_hu
    have hsum_t_nn : 0 ≤ ∑ x ∈ t, u x := Finset.sum_nonneg ht_hu
    have hexp_mono : Real.exp (∑ x ∈ t, u x) ≤ Real.exp (u a + ∑ x ∈ t, u x) :=
      Real.exp_le_exp.mpr (by linarith)
    have hmul_a : u a * (∏ x ∈ t, (1 + u x)) ≤ u a * Real.exp (∑ x ∈ t, u x) :=
      mul_le_mul_of_nonneg_left h_exp ha0
    calc (1 + u a) * (∏ x ∈ t, (1 + u x)) - 1
        = ((∏ x ∈ t, (1 + u x)) - 1) + u a * (∏ x ∈ t, (1 + u x)) := by ring
      _ ≤ Real.exp (∑ x ∈ t, u x) * (∑ x ∈ t, u x) +
            u a * Real.exp (∑ x ∈ t, u x) := by linarith
      _ = Real.exp (∑ x ∈ t, u x) * (u a + ∑ x ∈ t, u x) := by ring
      _ ≤ Real.exp (u a + ∑ x ∈ t, u x) * (u a + ∑ x ∈ t, u x) :=
          mul_le_mul_of_nonneg_right hexp_mono (by linarith)

private lemma card_target_primes_le
    (N : ℕ) (z : ℝ) (E : Finset ℕ)
    (hN2 : 2 ≤ N) (hz2 : 2 < z)
    (hE : ∀ p ∈ E, p.Prime ∧ z ≤ (p : ℝ) ∧ p ∣ N) :
    (E.card : ℝ) * Real.log z ≤ Real.log (N : ℝ) := by
  have hsub : E ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hp_pr, _, hp_dvd⟩ := hE p hp
    exact Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩
  have hsplit : E ∪ (N.primeFactors \ E) = N.primeFactors :=
    Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint E (N.primeFactors \ E) := Finset.disjoint_sdiff
  have hdvd_pf : (∏ p ∈ E, p) ∣ (∏ p ∈ N.primeFactors, p) := by
    refine ⟨∏ p ∈ N.primeFactors \ E, p, ?_⟩
    rw [← Finset.prod_union hdisj, hsplit]
  have hdvd_N : (∏ p ∈ E, p) ∣ N := dvd_trans hdvd_pf (Nat.prod_primeFactors_dvd N)
  have hprod_le_N : ∏ p ∈ E, p ≤ N := Nat.le_of_dvd (by omega) hdvd_N
  have hz_pow : z ^ E.card ≤ ∏ p ∈ E, (p : ℝ) := by
    calc z ^ E.card = ∏ _p ∈ E, z := by simp
      _ ≤ ∏ p ∈ E, (p : ℝ) := by
          gcongr with p hp
          exact (hE p hp).2.1
  have hz_le_N : z ^ E.card ≤ (N : ℝ) := by
    have hc : (∏ p ∈ E, (p : ℝ)) ≤ (N : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast hprod_le_N
    exact le_trans hz_pow hc
  have hz_pos : 0 < z := by linarith
  calc (E.card : ℝ) * Real.log z
      = Real.log (z ^ E.card) := (Real.log_pow z E.card).symm
    _ ≤ Real.log (N : ℝ) := Real.log_le_log (pow_pos hz_pos E.card) hz_le_N

private def gFun (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

private lemma factor_sub_one_le
    (N : ℕ) (z : ℝ) (E : Finset ℕ)
    (hN2 : 2 ≤ N) (hz2 : 2 < z)
    (hE : ∀ p ∈ E, p.Prime ∧ z ≤ (p : ℝ) ∧ p ∣ N) :
    (∏ p ∈ E, (1 - gFun p)⁻¹) - 1 ≤
      Real.exp (Real.log (N : ℝ) / ((z - 2) * Real.log z)) /
        (1 - 1 / (z - 1)) * (∑ p ∈ E, gFun p) := by
  let u : ℕ → ℝ := fun p => gFun p / (1 - gFun p)
  have hz1_pos : 0 < 1 - 1 / (z - 1) := by
    have hlt : 1 / (z - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hu_nn : ∀ p ∈ E, 0 ≤ u p := by
    intro p hp
    have hpz : z ≤ (p : ℝ) := (hE p hp).2.1
    have hgp_pos : 0 < gFun p := by unfold gFun; exact div_pos zero_lt_one (by linarith)
    have hgp_le : gFun p ≤ 1 / (z - 1) := by
      unfold gFun; exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have h1mg_pos : 0 < 1 - gFun p := by linarith
    exact div_nonneg hgp_pos.le h1mg_pos.le
  have hprod_eq : (∏ p ∈ E, (1 - gFun p)⁻¹) = ∏ p ∈ E, (1 + u p) := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpz : z ≤ (p : ℝ) := (hE p hp).2.1
    have hgp_le : gFun p ≤ 1 / (z - 1) := by
      unfold gFun; exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have h1mg_ne : 1 - gFun p ≠ 0 := by linarith
    dsimp [u]
    field_simp [h1mg_ne]
    ring
  have hsum_u_le_S : (∑ p ∈ E, u p) ≤ (∑ p ∈ E, gFun p) / (1 - 1 / (z - 1)) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hpz : z ≤ (p : ℝ) := (hE p hp).2.1
    have hgp_pos : 0 < gFun p := by unfold gFun; exact div_pos zero_lt_one (by linarith)
    have hgp_le : gFun p ≤ 1 / (z - 1) := by
      unfold gFun; exact one_div_le_one_div_of_le (by linarith) (by linarith)
    dsimp [u]
    have h1mg_pos : 0 < 1 - gFun p := by linarith
    rw [div_le_div_iff₀ h1mg_pos hz1_pos]
    nlinarith
  have hsum_u_le_K : (∑ p ∈ E, u p) ≤ Real.log (N : ℝ) / ((z - 2) * Real.log z) := by
    have hu_le : ∀ p ∈ E, u p ≤ 1 / (z - 2) := by
      intro p hp
      have hpz : z ≤ (p : ℝ) := (hE p hp).2.1
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp2_ne : (p : ℝ) - 2 ≠ 0 := by linarith
      have hu_eq : u p = 1 / ((p : ℝ) - 2) := by
        dsimp [u]; unfold gFun
        have h1mg_eq : 1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
          field_simp [hp1_ne]; ring
        rw [h1mg_eq]
        field_simp [hp1_ne, hp2_ne]
      rw [hu_eq]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have hz2_pos : 0 < z - 2 := by linarith
    have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
    have hcard := card_target_primes_le N z E hN2 hz2 hE
    calc (∑ p ∈ E, u p)
        ≤ ∑ _p ∈ E, (1 / (z - 2)) := Finset.sum_le_sum hu_le
      _ = (E.card : ℝ) / (z - 2) := by simp [div_eq_mul_inv]
      _ ≤ Real.log (N : ℝ) / ((z - 2) * Real.log z) := by
          rw [div_le_div_iff₀ hz2_pos (mul_pos hz2_pos hlogz_pos)]
          nlinarith
  rw [hprod_eq]
  have hsum_u_nn : 0 ≤ ∑ p ∈ E, u p := Finset.sum_nonneg hu_nn
  calc (∏ p ∈ E, (1 + u p)) - 1
      ≤ Real.exp (∑ p ∈ E, u p) * (∑ p ∈ E, u p) :=
        prod_one_add_sub_one_le E u hu_nn
    _ ≤ Real.exp (Real.log (N : ℝ) / ((z - 2) * Real.log z)) *
          ((∑ p ∈ E, gFun p) / (1 - 1 / (z - 1))) :=
        mul_le_mul (Real.exp_le_exp.mpr hsum_u_le_K) hsum_u_le_S hsum_u_nn (Real.exp_nonneg _)
    _ = Real.exp (Real.log (N : ℝ) / ((z - 2) * Real.log z)) /
          (1 - 1 / (z - 1)) * (∑ p ∈ E, gFun p) := by ring

private def probFun (H A : Finset ℕ) : ℝ :=
  (∏ p ∈ A, gFun p) * (∏ p ∈ H.filter (fun q => q ∉ A), (1 - gFun p))

private def meanFun (H : Finset ℕ) (P : Finset ℕ → ℝ) : ℝ :=
  ∑ A ∈ H.powerset, probFun H A * P A

private lemma conditioning_mean_le
    (z : ℝ) (H E H' : Finset ℕ) (P : Finset ℕ → ℝ)
    (hz2 : 2 < z) (hH : ∀ p ∈ H, p.Prime ∧ z ≤ (p : ℝ))
    (hP_nn : ∀ A ⊆ H, 0 ≤ P A) (hE_sub : E ⊆ H)
    (hH'_mem : ∀ p, p ∈ H' ↔ p ∈ H ∧ p ∉ E) :
    meanFun H' P ≤ (∏ p ∈ E, (1 - gFun p)⁻¹) * meanFun H P := by
  have hH'_sub : H' ⊆ H := fun p hp => ((hH'_mem p).mp hp).1
  have hg_pos : ∀ p ∈ H, 0 < gFun p := by
    intro p hp
    have hpz := (hH p hp).2
    unfold gFun
    exact div_pos zero_lt_one (by linarith)
  have h1mg_pos : ∀ p ∈ H, 0 < 1 - gFun p := by
    intro p hp
    have hpz := (hH p hp).2
    have hlt : gFun p < 1 := by
      unfold gFun
      exact (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hinv_prod : (∏ p ∈ E, (1 - gFun p)⁻¹) * (∏ p ∈ E, (1 - gFun p)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun p hp => inv_mul_cancel₀ (h1mg_pos p (hE_sub hp)).ne')
  have hterm_eq : ∀ A ∈ H'.powerset,
      probFun H' A * P A = (∏ p ∈ E, (1 - gFun p)⁻¹) * (probFun H A * P A) := by
    intro A hA
    have hA_sub : A ⊆ H' := Finset.mem_powerset.mp hA
    have hfilt_disj : Disjoint (H'.filter (fun q => q ∉ A)) E := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact ((hH'_mem q).mp (Finset.mem_filter.mp hq1).1).2 hq2
    have hfilt_union : H.filter (fun q => q ∉ A) = (H'.filter (fun q => q ∉ A)) ∪ E := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_union, hH'_mem]
      constructor
      · rintro ⟨hqH, hqA⟩
        by_cases hqE : q ∈ E
        · exact Or.inr hqE
        · exact Or.inl ⟨⟨hqH, hqE⟩, hqA⟩
      · rintro (⟨⟨hqH, _⟩, hqA⟩ | hqE)
        · exact ⟨hqH, hqA⟩
        · refine ⟨hE_sub hqE, fun hqA => ?_⟩
          exact ((hH'_mem q).mp (hA_sub hqA)).2 hqE
    have hprob_A : probFun H A = probFun H' A * (∏ p ∈ E, (1 - gFun p)) := by
      unfold probFun
      rw [hfilt_union, Finset.prod_union hfilt_disj]
      ring
    rw [hprob_A]
    calc probFun H' A * P A
        = 1 * (probFun H' A * P A) := (one_mul _).symm
      _ = ((∏ p ∈ E, (1 - gFun p)⁻¹) * (∏ p ∈ E, (1 - gFun p))) * (probFun H' A * P A) := by
          rw [hinv_prod]
      _ = (∏ p ∈ E, (1 - gFun p)⁻¹) * ((probFun H' A * (∏ p ∈ E, (1 - gFun p))) * P A) := by
          ring
  have hterm_nn : ∀ B ∈ H.powerset, 0 ≤ probFun H B * P B := by
    intro B hB
    have hB_sub : B ⊆ H := Finset.mem_powerset.mp hB
    have hp1 : 0 ≤ ∏ p ∈ B, gFun p :=
      Finset.prod_nonneg (fun p hp => (hg_pos p (hB_sub hp)).le)
    have hp2 : 0 ≤ ∏ p ∈ H.filter (fun q => q ∉ B), (1 - gFun p) :=
      Finset.prod_nonneg (fun p hp => (h1mg_pos p (Finset.mem_filter.mp hp).1).le)
    exact mul_nonneg (mul_nonneg hp1 hp2) (hP_nn B hB_sub)
  have hF_nn : 0 ≤ ∏ p ∈ E, (1 - gFun p)⁻¹ :=
    Finset.prod_nonneg (fun p hp => inv_nonneg.mpr (h1mg_pos p (hE_sub hp)).le)
  have hpow_sub : H'.powerset ⊆ H.powerset :=
    Finset.powerset_mono.mpr hH'_sub
  unfold meanFun
  calc (∑ A ∈ H'.powerset, probFun H' A * P A)
      = ∑ A ∈ H'.powerset, (∏ p ∈ E, (1 - gFun p)⁻¹) * (probFun H A * P A) :=
        Finset.sum_congr rfl hterm_eq
    _ = (∏ p ∈ E, (1 - gFun p)⁻¹) * ∑ A ∈ H'.powerset, probFun H A * P A := by
        rw [← Finset.mul_sum]
    _ ≤ (∏ p ∈ E, (1 - gFun p)⁻¹) * ∑ B ∈ H.powerset, probFun H B * P B :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hpow_sub (fun B hB _ => hterm_nn B hB))
          hF_nn

end

end AlpogeLiuChenRefund

theorem Conjectures.Goldbach.AlpogeLiuChenTargetPrimeConditioningRefund : (by
  classical
  exact
    let g := fun p : ℕ => 1/((p : ℝ)-1)
    let prob := fun (H A : Finset ℕ) =>
      (∏ p ∈ A, g p) *
        (∏ p ∈ (H.filter (fun q => q ∉ A)), (1-g p))
    let mean := fun (H : Finset ℕ) (P : Finset ℕ → ℝ) =>
      ∑ A ∈ H.powerset, prob H A * P A
    ∀ (N : ℕ) (z : ℝ) (H : Finset ℕ) (P : Finset ℕ → ℝ),
      2 ≤ N → 2 < z → (∀ p ∈ H, p.Prime ∧ z ≤ (p : ℝ)) →
      (∀ A ⊆ H, 0 ≤ P A) →
      let E := H.filter (fun p => p ∣ N)
      let H' := H.filter (fun p => p ∉ E)
      let K := Real.log (N : ℝ)/((z-2)*Real.log z)
      let S := ∑ p ∈ E, g p
      let F := ∏ p ∈ E, (1-g p)⁻¹
      mean H' P ≤ F * mean H P ∧
      F - 1 ≤ Real.exp K/(1-1/(z-1))*S ∧
      (∀ C : ℝ, 0 ≤ C → C*(Real.exp K/(1-1/(z-1))) ≤ 1/2 →
        C*(F-1) ≤ S/2)) := by
  classical
  intro g prob mean N z H P hN2 hz2 hH hP_nn E H' K S F
  have hE_sub : E ⊆ H := by
    intro p hp
    have hm : p ∈ H ∧ p ∣ N := by simpa only [E, Finset.mem_filter] using hp
    exact hm.1
  have hE_props : ∀ p ∈ E, p.Prime ∧ z ≤ (p : ℝ) ∧ p ∣ N := by
    intro p hp
    have hm : p ∈ H ∧ p ∣ N := by simpa only [E, Finset.mem_filter] using hp
    exact ⟨(hH p hm.1).1, (hH p hm.1).2, hm.2⟩
  have hprob : ∀ H₀ A, prob H₀ A = AlpogeLiuChenRefund.probFun H₀ A := by
    intro H₀ A
    dsimp [prob]
    unfold AlpogeLiuChenRefund.probFun AlpogeLiuChenRefund.gFun
    refine congrArg ((∏ p ∈ A, (1 / ((p : ℝ) - 1))) * ·) (Finset.prod_congr ?_ (fun _ _ => rfl))
    ext q
    simp only [Finset.mem_filter]
  have hmean : ∀ H₀, mean H₀ P = AlpogeLiuChenRefund.meanFun H₀ P := by
    intro H₀
    dsimp [mean]
    unfold AlpogeLiuChenRefund.meanFun
    exact Finset.sum_congr rfl (fun A _ => by rw [hprob H₀ A])
  have h1 : mean H' P ≤ F * mean H P := by
    rw [hmean H', hmean H]
    exact AlpogeLiuChenRefund.conditioning_mean_le z H E H' P hz2 hH hP_nn hE_sub
      (fun p => by simp only [H', Finset.mem_filter])
  have h2 : F - 1 ≤ Real.exp K / (1 - 1 / (z - 1)) * S :=
    AlpogeLiuChenRefund.factor_sub_one_le N z E hN2 hz2 hE_props
  refine ⟨h1, h2, ?_⟩
  intro C hC_nn hC_bound
  have hS_nn : 0 ≤ S := by
    dsimp [S, g]
    refine Finset.sum_nonneg (fun p hp => ?_)
    have hpz := (hE_props p hp).2.1
    exact div_nonneg zero_le_one (by linarith)
  calc C * (F - 1)
      ≤ C * (Real.exp K / (1 - 1 / (z - 1)) * S) := mul_le_mul_of_nonneg_left h2 hC_nn
    _ = (C * (Real.exp K / (1 - 1 / (z - 1)))) * S := by ring
    _ ≤ (1 / 2) * S := mul_le_mul_of_nonneg_right hC_bound hS_nn
    _ = S / 2 := by ring
