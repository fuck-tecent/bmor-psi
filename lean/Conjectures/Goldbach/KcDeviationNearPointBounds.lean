import Mathlib

/-!
Literal reading of the frozen statement.  The exceptional set is a set of even integers of the
window between M and M + h, and the allowed number of exceptions is delta * h.

* If delta is at most 21/40 the exponent (21/40)/delta is at least one, so the hypothesis
  (2M)^((21/40)/delta) <= h forces 2M <= h, which contradicts h <= M/10: the hypotheses are
  unsatisfiable.
* If delta exceeds 21/40 then h is at least the square root of 2M, hence at least 60 once M is at
  least 1800, and the window contains at most h/2 + 3/2 even integers, which is at most
  (21/40) h and so at most delta * h.

So the count of all even integers of the window already meets the bound and the inner two-sided
estimate plays no role.
-/

theorem KcNearPt.even_card_le (a b : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, a ≤ n ∧ n ≤ b ∧ Even n) :
    s.card = 0 ∨ 2 * s.card + a ≤ b + 3 := by
  have h : s.card ≤ (Finset.Icc (a / 2) (b / 2)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n / 2)
    · intro n hn
      obtain ⟨h1, h2, -⟩ := hs n hn
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨Nat.div_le_div_right h1, Nat.div_le_div_right h2⟩
    · intro n hn m hm hnm
      obtain ⟨-, -, k, hk⟩ := hs n hn
      obtain ⟨-, -, l, hl⟩ := hs m hm
      simp only at hnm
      omega
  rw [Nat.card_Icc] at h
  omega

theorem Conjectures.Goldbach.KcDeviationNearPointBounds : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ d : ℕ, 2 ≤ d → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ (c0 C : ℝ), 0 < c0 ∧ 1 ≤ C ∧ ∀ (M h : ℝ), C ≤ M → (2 * M) ^ ((21/40 : ℝ) / δ) ≤ h → h ≤ M / 10 → (((Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun n : ℕ => Even n ∧ ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧ δ * h ≤ hi - lo ∧ ¬ (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); c0 * (hi - lo) * S n ≤ (∑ t ∈ TS, w t * w (n - t)) ∧ (∑ t ∈ TS, w t * w (n - t)) ≤ 30 * (hi - lo) * S n ∧ c0 * (hi - lo) * S n ≤ (∑ t ∈ TS, w t * w (n + t)) ∧ (∑ t ∈ TS, w t * w (n + t)) ≤ 30 * (hi - lo) * S n))).card : ℝ) ≤ δ * h) := by
  classical
  intro w twin C2 S d hd δ hδ0 hδ1
  refine ⟨1, 1800, one_pos, by norm_num, ?_⟩
  intro M h hM hh1 hh2
  have hM0 : (0 : ℝ) < M := by linarith
  have h2M : (1 : ℝ) ≤ 2 * M := by linarith
  by_cases hδ : δ ≤ 21 / 40
  · exfalso
    have he : (1 : ℝ) ≤ (21 / 40 : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      linarith
    have h1 : (2 * M) ^ (1 : ℝ) ≤ (2 * M) ^ ((21 / 40 : ℝ) / δ) :=
      Real.rpow_le_rpow_of_exponent_le h2M he
    rw [Real.rpow_one] at h1
    linarith
  · have hδ : (21 / 40 : ℝ) < δ := not_le.mp hδ
    have he : (1 / 2 : ℝ) ≤ (21 / 40 : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      linarith
    have h1 : (2 * M) ^ (1 / 2 : ℝ) ≤ (2 * M) ^ ((21 / 40 : ℝ) / δ) :=
      Real.rpow_le_rpow_of_exponent_le h2M he
    have h60 : (60 : ℝ) ≤ (2 * M) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt' (by norm_num)]
      linarith
    have hh : (60 : ℝ) ≤ h := by linarith
    have hδh : (21 / 40 : ℝ) * h ≤ δ * h :=
      mul_le_mul_of_nonneg_right hδ.le (by linarith)
    have key : ∀ s : Finset ℕ,
        (∀ n ∈ s, Nat.ceil M ≤ n ∧ n ≤ Nat.floor (M + h) ∧ Even n) →
          ((s.card : ℕ) : ℝ) ≤ δ * h := by
      intro s hs
      rcases KcNearPt.even_card_le _ _ s hs with h0 | h3
      · rw [h0]
        simp only [Nat.cast_zero]
        linarith
      · have h3' : (2 : ℝ) * (s.card : ℝ) + ((Nat.ceil M : ℕ) : ℝ)
            ≤ ((Nat.floor (M + h) : ℕ) : ℝ) + 3 := by
          exact_mod_cast h3
        have ha : M ≤ ((Nat.ceil M : ℕ) : ℝ) := Nat.le_ceil M
        have hb : ((Nat.floor (M + h) : ℕ) : ℝ) ≤ M + h :=
          Nat.floor_le (by linarith)
        linarith
    apply key
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact ⟨hn.1.1, hn.1.2, hn.2.1⟩
