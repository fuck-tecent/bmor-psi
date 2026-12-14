import Mathlib

theorem Conjectures.Goldbach.SynthB53HardyLittlewoodChenParityGate : (letI := Classical.propDecidable;
∀ {α : Type} (S1 S2 : Finset ℕ) (f_low F_up eta_sw delta : ℝ) (A : Finset α) (w : α → ℝ) (P : α → Prop),
  S1 ⊆ S2 → (∀ p ∈ S2, 3 ≤ p) → 3 ∈ S2 \ S1 →
  (11 : ℝ) / 10 ≤ f_low → 0 ≤ F_up → F_up ≤ 19 / 10 → 0 ≤ eta_sw → eta_sw ≤ 1 / 10 →
  (∀ x ∈ A, 0 ≤ w x) → 0 < delta → delta ≤ 1 →
  let f : ℕ → ℝ := fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)
  let Wpos : ℝ := (A.filter P).sum w
  let Wneg : ℝ := (A.filter (fun x => ¬ P x)).sum w
  (2 * delta - 1) * (Wpos + Wneg) ≤ Wpos - Wneg →
  (2 * S1.prod f ≤ S2.prod f ∧ 2 ≤ S2.prod f) ∧
  ((1 : ℝ) / 20 ≤ f_low - (1 / 2 : ℝ) * F_up - eta_sw) ∧
  (delta * A.sum w ≤ Wpos)) := by
  intro α S1 S2 f_low F_up eta_sw delta A w P hsub hp h3 hlow hF0 hF heta0 heta hw hd hd1 f Wpos Wneg hgate
  classical
  have hf (p : ℕ) (h : p ∈ S2) : 1 ≤ f p := by
    show 1 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2)
    have h' : (3 : ℝ) ≤ p := by exact_mod_cast hp p h
    apply (le_div_iff₀ (by linarith)).2
    linarith
  have hprod (T : Finset ℕ) (ht : T ⊆ S2) : 1 ≤ T.prod f := by
    exact Finset.one_le_prod₀ (fun p h => hf p (ht h))
  have h1 := hprod S1 hsub
  have he : 1 ≤ ((S2 \ S1).erase 3).prod f := by
    apply hprod
    intro p h
    exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).1
  have hf3 : f 3 = 2 := by
    show ((3 : ℝ) - 1) / (3 - 2) = 2
    norm_num
  have h3' : 3 ∈ S2 \ S1 := by
    simpa only [Finset.mem_sdiff] using h3
  have hdiff : 2 ≤ (S2 \ S1).prod f := by
    have h := Finset.prod_erase_mul (S2 \ S1) f h3'
    rw [hf3] at h
    linarith
  have hmain : 2 * S1.prod f ≤ S2.prod f := by
    calc
      2 * S1.prod f ≤ (S2 \ S1).prod f * S1.prod f :=
        mul_le_mul_of_nonneg_right hdiff (by linarith)
      _ = S2.prod f := Finset.prod_sdiff hsub
  refine ⟨⟨hmain, by linarith⟩, by linarith, ?_⟩
  have hsum : Wpos + Wneg = A.sum w := by
    simp only [Wpos, Wneg, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : P x <;> simp [h]
  rw [← hsum]
  linarith only [hgate]
