import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

theorem Conjectures.TwinPrimes.SmoothGapTwoMassToDyadicTwins : (by
  classical
  exact
    let w := fun n : ℕ => if 3<n ∧ n.Prime then Real.log (n : ℝ) else 0
        ∀ (W : ℝ → ℝ) (c : ℝ), 0<c → (∀ x, 0≤W x ∧ W x≤1) →
        (∀ x, x ∉ Set.Ioo (1 : ℝ) 2 → W x=0) →
        (∃ X₁ : ℕ, ∀ X≥X₁, c*(X : ℝ) ≤
          ∑ n ∈ Finset.Icc 1 (2*X), w n*w (n+2)*W ((n : ℝ)/X)) →
        ∃ X₀ : ℕ, 4≤X₀ ∧ ∀ X≥X₀,
          c*(X : ℝ)/(Real.log (2*(X : ℝ)+2))^2 ≤
           (((Finset.Ioo X (2*X)).filter (fun n => n.Prime ∧ (n+2).Prime)).card : ℝ)) := by
  classical
  intro w W c _ hW hs hmass
  obtain ⟨X₁, hmass⟩ := hmass
  refine ⟨max 4 X₁, le_max_left .., ?_⟩
  intro X hX
  have hx4 : 4 ≤ X := (le_max_left ..).trans hX
  have hx : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  let L := Real.log (2*(X:ℝ)+2)
  let P (n : ℕ) := n ∈ Finset.Ioo X (2*X) ∧ n.Prime ∧ (n+2).Prime
  have hL : 0 < L := Real.log_pos (by linarith)
  have hpoint (n : ℕ) (hn : n ∈ Finset.Icc 1 (2*X)) :
      w n * w (n+2) * W ((n:ℝ)/X) ≤ if P n then L^2 else 0 := by
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    by_cases hi : n ∈ Finset.Ioo X (2*X)
    · by_cases hp : n.Prime ∧ (n+2).Prime
      · rw [ite_eq_left (show P n from ⟨hi, hp⟩)]
        have hn3 : 3 < n := by have := (Finset.mem_Ioo.mp hi).1; omega
        have hn3' : 3 < n+2 := by omega
        simp only [w, ite_eq_left (And.intro hn3 hp.1), ite_eq_left (And.intro hn3' hp.2)]
        have hnpos : 0 < (n:ℝ) := by exact_mod_cast hn1
        have hn2' : (n:ℝ) ≤ 2*X := by exact_mod_cast hn2
        have hlog1 : Real.log (n:ℝ) ≤ L := Real.log_le_log hnpos (by linarith)
        have hlog2 : Real.log ((n+2:ℕ):ℝ) ≤ L := by
          apply Real.log_le_log (by positivity)
          push_cast
          linarith
        have hnonneg : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
        have hnonneg' : 0 ≤ Real.log ((n+2:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n+2))
        calc
          _ ≤ (Real.log (n:ℝ) * Real.log ((n+2:ℕ):ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (hW _).2 (mul_nonneg hnonneg hnonneg')
          _ ≤ L^2 := by rw [mul_one, sq]; exact mul_le_mul hlog1 hlog2 hnonneg' hL.le
      · rw [ite_eq_right (show ¬ P n from fun h => hp h.2)]
        by_cases hpn : n.Prime
        · have hnq : ¬ (n+2).Prime := fun h => hp ⟨hpn,h⟩
          simp [w, hnq]
        · simp [w, hpn]
    · rw [ite_eq_right (show ¬ P n from fun h => hi h.1)]
      have hout : (n:ℝ)/X ∉ Set.Ioo (1:ℝ) 2 := by
        intro h
        apply hi
        apply Finset.mem_Ioo.mpr
        constructor
        · exact_mod_cast (one_lt_div hx).mp h.1
        · exact_mod_cast (div_lt_iff₀ hx).mp h.2
      simp [hs _ hout]
  have hset : (Finset.Icc 1 (2*X)).filter P =
      (Finset.Ioo X (2*X)).filter (fun n => n.Prime ∧ (n+2).Prime) := by
    ext n
    simp [P, Finset.mem_Ioo, Finset.mem_Icc]
    omega
  apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
  calc
    _ ≤ _ := hmass X ((le_max_right ..).trans hX)
    _ ≤ _ := Finset.sum_le_sum hpoint
    _ = _ := by rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul]
