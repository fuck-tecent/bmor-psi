import Mathlib

private theorem removedMass (P : Finset ℕ) (D : ℕ) (hD : 0 < D)
    (hp : ∀ p ∈ P, Nat.Prime p) :
    |(∑ p ∈ P, Real.log p) - (∑ p ∈ P.filter (fun p => ¬ p ∣ D), Real.log p)| ≤
       Real.log D := by
  let R := P.filter (fun p => p ∣ D)
  have hs : R ⊆ D.primeFactors := by
    intro p h
    obtain ⟨hP, hd⟩ := Finset.mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨hp p hP, hd, hD.ne'⟩
  have hdvd : (∏ p ∈ R, p) ∣ D :=
    dvd_trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hs) D.prod_primeFactors_dvd
  have hprod : 0 < ∏ p ∈ R, p := Nat.pos_of_dvd_of_pos hdvd hD
  have hnz : ∀ p ∈ R, (p : ℝ) ≠ 0 := by
    intro p h
    exact_mod_cast (Nat.prime_of_mem_primeFactors (hs h)).ne_zero
  have heq := P.sum_filter_add_sum_filter_not (fun p => p ∣ D) (fun p => Real.log p)
  rw [← heq, add_sub_cancel_right, ← Real.log_prod hnz, ← Nat.cast_prod]
  rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hprod))]
  exact Real.log_le_log (by exact_mod_cast hprod) (by exact_mod_cast Nat.le_of_dvd hD hdvd)

private theorem signProjection {r : ℕ} (f a : Fin r → ℝ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (ha : ∀ i, a i = 1 ∨ a i = -1) :
    (∑ S ∈ (Finset.univ : Finset (Fin r)).powerset, (∏ i ∈ S, a i) * ∏ i ∈ S, f i) =
      if ∀ i, f i = a i then (2:ℝ)^r else 0 := by
  classical
  calc
    _ = ∏ i, (1 + a i * f i) := by
      rw [Finset.prod_one_add]
      simp only [Finset.prod_mul_distrib]
    _ = _ := by
      split_ifs with h
      · have htwo : ∀ i, 1 + a i * f i = 2 := by
          intro i
          rw [h i]
          rcases ha i with hi | hi <;> norm_num [hi]
        simp [htwo]
      · obtain ⟨i, hi⟩ := not_forall.mp h
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rcases ha i with ha' | ha' <;> rcases hf i with hf' | hf' <;>
          norm_num [ha', hf'] at hi <;> norm_num [ha', hf']

private theorem nonemptySum {r : ℕ} (a : Fin r → ℝ)
    (ha : ∀ i, a i = 1 ∨ a i = -1) (W : Finset (Fin r) → ℝ) (E : ℝ)
    (hW : ∀ S : Finset (Fin r), S.Nonempty → |W S| ≤ E) :
    |(∑ S ∈ (Finset.univ : Finset (Fin r)).powerset, (∏ i ∈ S, a i) * W S) - W ∅| ≤
      ((2:ℝ)^r-1)*E := by
  classical
  let F := (Finset.univ : Finset (Fin r)).powerset
  let g (S : Finset (Fin r)) := (∏ i ∈ S, a i) * W S
  have he : (∅ : Finset (Fin r)) ∈ F := by simp [F]
  have h0 : g ∅ = W ∅ := by simp [g]
  have hcard : ((F.erase ∅).card : ℝ) = (2:ℝ)^r - 1 := by
    rw [Finset.card_erase_of_mem he, Nat.cast_sub (Finset.card_pos.mpr ⟨_, he⟩)]
    simp [F]
  change |(∑ S ∈ F, g S) - W ∅| ≤ _
  rw [← h0, ← Finset.sum_erase_eq_sub he]
  calc
    _ ≤ ∑ S ∈ F.erase ∅, |g S| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ F.erase ∅, E := by
      apply Finset.sum_le_sum
      intro S hS
      have habs (i : Fin r) : |a i| = 1 := by
        rcases ha i with h | h <;> simp [h]
      simpa [g, abs_mul, Finset.abs_prod, habs] using
        hW S (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

set_option maxHeartbeats 900000 in
theorem Conjectures.Goldbach.CommonPrimeSignVectorDiscrepancy : (by
  classical
  exact
    ∀ (r D X : ℕ), 0 < D → 2 ≤ X →
    ∀ f : Fin r → ℕ → ℝ, (∀ i p, f i p = 1 ∨ f i p = -1) →
    let P := (Finset.Icc 2 X).filter Nat.Prime
    let Q := P.filter fun p => ¬ p ∣ D
    ∀ E : ℝ, 0 ≤ E →
      (∀ S : Finset (Fin r), S.Nonempty →
        |∑ p ∈ Q, Real.log p * ∏ i ∈ S, f i p| ≤ E) →
      ∀ a : Fin r → ℝ, (∀ i, a i = 1 ∨ a i = -1) →
        |(∑ p ∈ Q.filter (fun p => ∀ i, f i p = a i), Real.log p) -
         (∑ p ∈ P, Real.log p) / 2^r| ≤ (1-1/(2:ℝ)^r)*E + Real.log D / 2^r) := by
  classical
  intro r D X hD _hX f hf
  intro P Q
  intro E _hE hW a ha
  let W := fun S : Finset (Fin r) => ∑ p ∈ Q, Real.log p * ∏ i ∈ S, f i p
  let A := ∑ p ∈ Q.filter (fun p => ∀ i, f i p = a i), Real.log p
  let B := ∑ p ∈ P, Real.log p
  let m := (2:ℝ)^r
  have hm : 0 < m := by unfold m; positivity
  have hid :
      (∑ S ∈ (Finset.univ : Finset (Fin r)).powerset, (∏ i ∈ S, a i) * W S) = A * m := by
    unfold W A m
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_filter, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    calc
      _ = Real.log p * (∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
          (∏ i ∈ S, a i) * ∏ i ∈ S, f i p) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        ring
      _ = _ := by
        rw [signProjection (fun i => f i p) a (fun i => hf i p) ha]
        split <;> simp
  have hmain := nonemptySum a ha W E hW
  rw [hid] at hmain
  have herr : |W ∅ - B| ≤ Real.log D := by
    rw [abs_sub_comm]
    simpa [B, W, Q] using removedMass P D hD (fun p hp => (Finset.mem_filter.mp hp).2)
  change |A - B / m| ≤ (1 - 1/m) * E + Real.log D / m
  calc
    _ = |A*m - B| / m := by
      rw [show A - B/m = (A*m - B)/m by field_simp, abs_div, abs_of_pos hm]
    _ ≤ ((m-1)*E + Real.log D) / m := by
      apply div_le_div_of_nonneg_right _ hm.le
      exact (abs_sub_le _ (W ∅) _).trans (add_le_add hmain herr)
    _ = _ := by field_simp
