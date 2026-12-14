import Mathlib

theorem Conjectures.Goldbach.Ms01RamareMarkedReplacementAndShiftedBijection : (letI := Classical.propDecidable;
(∀ (Q : Finset ℕ) (g : ℕ → ℂ) (B : ℕ → ℝ) (C : ℝ),
  (∀ p ∈ Q, p.Prime) →
  1 ≤ C →
  (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → g (a * b) = g a * g b) →
  (∀ t : ℕ, 1 ≤ t → 0 ≤ B t ∧ ‖g t‖ ≤ B t) →
  (∀ d t : ℕ, 1 ≤ t → d ∣ t → B (t / d) ≤ B t) →
  (∀ p ∈ Q, ‖g p‖ ≤ C) →
  let r : ℕ → ℕ := fun t => (Q.filter (fun p => p ∣ t)).card
  let g_mark : ℕ → ℂ := fun t =>
    (Q.filter (fun p => p ∣ t)).sum
      (fun p => (g p * g (t / p)) / (((1 + r (t / p) : ℕ) : ℂ)))
  (∀ t : ℕ, 1 ≤ t → 1 ≤ r t → (∀ p ∈ Q, ¬ (p ^ 2 ∣ t)) → g_mark t = g t) ∧
  (∀ t : ℕ, 1 ≤ t → ‖g_mark t‖ ≤ C * B t)) ∧
(∀ (p p' : ℕ) (h u v : ℤ),
  p.Prime → p'.Prime → p ≠ p' →
  ((p' : ℤ) * u - (p : ℤ) * v = ((p : ℤ) - (p' : ℤ)) * h ↔
    ∃ m : ℤ, u + h = (p : ℤ) * m ∧ v + h = (p' : ℤ) * m))) := by
  constructor
  · intro Q g B C hQprime hC1 hmul hB hBmono hgQ r g_mark
    have hfilt_eq : ∀ x, @Finset.filter ℕ (fun p => p ∣ x) (fun p => Classical.propDecidable (p ∣ x)) Q = Q.filter (fun p => p ∣ x) :=
      fun x => Finset.filter_congr_decidable _ _ _
    have hr_def : ∀ x, r x = (Q.filter (fun p => p ∣ x)).card := fun x => by
      dsimp [r]; rw [hfilt_eq]
    have hg_def : ∀ x, g_mark x = (Q.filter (fun p => p ∣ x)).sum (fun p => (g p * g (x / p)) / (((1 + r (x / p) : ℕ) : ℂ))) := fun x => by
      dsimp [g_mark]; rw [hfilt_eq]
    constructor
    · intro t ht1 hrt1 hsqf
      have hterm : ∀ p ∈ Q.filter (fun p => p ∣ t),
          (g p * g (t / p)) / (((1 + r (t / p) : ℕ) : ℂ)) = g t / ((r t : ℕ) : ℂ) := by
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hpQ, hpdvd⟩ := hp
        have hpP : p.Prime := hQprime p hpQ
        have hnp2 : ¬ p ^ 2 ∣ t := hsqf p hpQ
        have hnp_div : ¬ p ∣ (t / p) := by
          intro hd
          apply hnp2
          obtain ⟨k, hk⟩ := hd
          refine ⟨k, ?_⟩
          have hmul_eq : p * (t / p) = t := Nat.mul_div_cancel' hpdvd
          rw [sq, mul_assoc, ← hk, hmul_eq]
        have hcop : Nat.Coprime p (t / p) := (hpP.coprime_iff_not_dvd).mpr hnp_div
        have hdiv_pos : 1 ≤ t / p := Nat.div_pos (Nat.le_of_dvd ht1 hpdvd) hpP.pos
        have hge : g p * g (t / p) = g t := by
          rw [← hmul p (t / p) hpP.one_le hdiv_pos hcop, Nat.mul_div_cancel' hpdvd]
        have hfilt : Q.filter (fun q => q ∣ t / p) = (Q.filter (fun q => q ∣ t)).erase p := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · intro ⟨hqQ, hqd⟩
            have hqne : q ≠ p := by
              intro hqp; subst hqp; exact hnp_div hqd
            exact ⟨hqne, hqQ, dvd_trans hqd (Nat.div_dvd_of_dvd hpdvd)⟩
          · intro ⟨hqne, hqQ, hqd⟩
            refine ⟨hqQ, ?_⟩
            have hqP : q.Prime := hQprime q hqQ
            have hcop_qp : Nat.Coprime q p := (Nat.coprime_primes hqP hpP).mpr hqne
            have hq_mul : q ∣ p * (t / p) := by rwa [Nat.mul_div_cancel' hpdvd]
            exact hcop_qp.dvd_of_dvd_mul_left hq_mul
        have hr_eq : 1 + r (t / p) = r t := by
          rw [hr_def, hr_def, hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hpQ, hpdvd⟩)]
          have hpos : 1 ≤ (Q.filter (fun q => q ∣ t)).card := by rwa [← hr_def]
          omega
        rw [hge, hr_eq]
      rw [hg_def, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← hr_def]
      have hrne : ((r t : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hrne]
    · intro t ht1
      by_cases hrt0 : r t = 0
      · have hempty : Q.filter (fun p => p ∣ t) = ∅ := Finset.card_eq_zero.mp (by rwa [← hr_def])
        rw [hg_def, hempty, Finset.sum_empty, norm_zero]
        have hB0 : 0 ≤ B t := (hB t ht1).1
        nlinarith
      · have hrt_pos : 0 < r t := Nat.pos_of_ne_zero hrt0
        have hterm_le : ∀ p ∈ Q.filter (fun p => p ∣ t),
            ‖(g p * g (t / p)) / (((1 + r (t / p) : ℕ) : ℂ))‖ ≤ (C * B t) / (r t : ℝ) := by
          intro p hp
          rw [Finset.mem_filter] at hp
          obtain ⟨hpQ, hpdvd⟩ := hp
          have hpP : p.Prime := hQprime p hpQ
          have hdiv_pos : 1 ≤ t / p := Nat.div_pos (Nat.le_of_dvd ht1 hpdvd) hpP.pos
          have hsub : (Q.filter (fun q => q ∣ t)).erase p ⊆ Q.filter (fun q => q ∣ t / p) := by
            intro q hq
            simp only [Finset.mem_erase, Finset.mem_filter] at hq ⊢
            obtain ⟨hqne, hqQ, hqd⟩ := hq
            refine ⟨hqQ, ?_⟩
            have hqP : q.Prime := hQprime q hqQ
            have hcop_qp : Nat.Coprime q p := (Nat.coprime_primes hqP hpP).mpr hqne
            have hq_mul : q ∣ p * (t / p) := by rwa [Nat.mul_div_cancel' hpdvd]
            exact hcop_qp.dvd_of_dvd_mul_left hq_mul
          have hcard : r t ≤ 1 + r (t / p) := by
            rw [hr_def, hr_def]
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hpQ, hpdvd⟩)] at h1
            omega
          have hnum : ‖g p * g (t / p)‖ ≤ C * B t := by
            rw [norm_mul]
            have h1 : ‖g p‖ ≤ C := hgQ p hpQ
            have h2 : ‖g (t / p)‖ ≤ B (t / p) := (hB (t / p) hdiv_pos).2
            have h3 : B (t / p) ≤ B t := hBmono p t ht1 hpdvd
            have h4 : ‖g (t / p)‖ ≤ B t := le_trans h2 h3
            have hB0 : 0 ≤ B t := (hB t ht1).1
            exact mul_le_mul h1 h4 (norm_nonneg _) (by linarith)
          rw [norm_div, Complex.norm_natCast]
          have hden_le : (r t : ℝ) ≤ ((1 + r (t / p) : ℕ) : ℝ) := by exact_mod_cast hcard
          have hrt_rpos : (0 : ℝ) < (r t : ℝ) := by exact_mod_cast hrt_pos
          have hCB_nn : 0 ≤ C * B t := mul_nonneg (by linarith) (hB t ht1).1
          calc ‖g p * g (t / p)‖ / ((1 + r (t / p) : ℕ) : ℝ)
              ≤ (C * B t) / ((1 + r (t / p) : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
            _ ≤ (C * B t) / (r t : ℝ) :=
                div_le_div_of_nonneg_left hCB_nn hrt_rpos hden_le
        rw [hg_def]
        calc ‖(Q.filter (fun p => p ∣ t)).sum (fun p => (g p * g (t / p)) / (((1 + r (t / p) : ℕ) : ℂ)))‖
            ≤ (Q.filter (fun p => p ∣ t)).sum (fun p => ‖(g p * g (t / p)) / (((1 + r (t / p) : ℕ) : ℂ))‖) :=
              norm_sum_le _ _
          _ ≤ (Q.filter (fun p => p ∣ t)).sum (fun _ => (C * B t) / (r t : ℝ)) :=
              Finset.sum_le_sum hterm_le
          _ = (r t : ℝ) * ((C * B t) / (r t : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← hr_def]
          _ = C * B t := by
              have hrne : (r t : ℝ) ≠ 0 := by exact_mod_cast hrt0
              field_simp [hrne]
  · intro p p' h u v hp hp' hne
    constructor
    · intro heq
      have hmul_eq : (p' : ℤ) * (u + h) = (p : ℤ) * (v + h) := by linarith
      have hcop_nat : Nat.Coprime p p' := (Nat.coprime_primes hp hp').mpr hne
      have hcop_int : IsCoprime (p : ℤ) (p' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_nat
      have hdvd : (p : ℤ) ∣ u + h := by
        have h1 : (p : ℤ) ∣ (p' : ℤ) * (u + h) := ⟨v + h, hmul_eq⟩
        exact hcop_int.dvd_of_dvd_mul_left h1
      obtain ⟨m, hm⟩ := hdvd
      refine ⟨m, hm, ?_⟩
      have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
      have h2 : (p : ℤ) * (v + h) = (p : ℤ) * ((p' : ℤ) * m) := by
        calc (p : ℤ) * (v + h) = (p' : ℤ) * (u + h) := hmul_eq.symm
          _ = (p' : ℤ) * ((p : ℤ) * m) := by rw [hm]
          _ = (p : ℤ) * ((p' : ℤ) * m) := by ring
      exact mul_left_cancel₀ hp_ne h2
    · rintro ⟨m, hu, hv⟩
      linarith [show (p' : ℤ) * (u + h) = (p : ℤ) * (v + h) by rw [hu, hv]; ring]
