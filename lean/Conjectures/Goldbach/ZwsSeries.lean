import Mathlib
theorem Conjectures.Goldbach.ZwsSeries : (by
  classical
  exact
    let S := fun N : ℕ =>
      2 * (⨅ n : ℕ, ∏ i ∈ Finset.range n, if (i+3).Prime then 1 - 1 / ((i:ℝ)+2)^2 else (1:ℝ)) *
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    ∀ N : ℕ, 1 ≤ S N) := by
  dsimp only
  intro N
  have htel : ∀ n : ℕ, (∏ i ∈ Finset.range n, (1 - 1 / ((i:ℝ)+2)^2)) = ((n:ℝ)+2)/(2*((n:ℝ)+1)) := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      have h1 : ((k:ℝ)+1) ≠ 0 := by positivity
      have h2 : ((k:ℝ)+2) ≠ 0 := by positivity
      field_simp
      ring
  have hgpos : ∀ i : ℕ, (0:ℝ) < 1 - 1 / ((i:ℝ)+2)^2 := by
    intro i
    have hsq : (4:ℝ) ≤ ((i:ℝ)+2)^2 := by
      have h0 : (0:ℝ) ≤ (i:ℝ) := Nat.cast_nonneg i
      nlinarith
    have hle : 1 / ((i:ℝ)+2)^2 ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  have hgle : ∀ i : ℕ, 1 - 1 / ((i:ℝ)+2)^2 ≤ (if (i+3).Prime then 1 - 1 / ((i:ℝ)+2)^2 else (1:ℝ)) := by
    intro i
    split_ifs with h
    · exact le_rfl
    · have hp := hgpos i
      have hx : (0:ℝ) < 1 / ((i:ℝ)+2)^2 := by positivity
      linarith
  have hP : ∀ n : ℕ, (1/2:ℝ) ≤ ∏ i ∈ Finset.range n, (if (i+3).Prime then 1 - 1 / ((i:ℝ)+2)^2 else (1:ℝ)) := by
    intro n
    have h1 : (∏ i ∈ Finset.range n, (1 - 1 / ((i:ℝ)+2)^2)) ≤
        ∏ i ∈ Finset.range n, (if (i+3).Prime then 1 - 1 / ((i:ℝ)+2)^2 else (1:ℝ)) :=
      Finset.prod_le_prod₀ (fun i _ => (hgpos i).le) (fun i _ => hgle i)
    rw [htel n] at h1
    have h2 : (1/2:ℝ) ≤ ((n:ℝ)+2)/(2*((n:ℝ)+1)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  have hA : (1/2:ℝ) ≤ ⨅ n : ℕ, ∏ i ∈ Finset.range n, (if (i+3).Prime then 1 - 1 / ((i:ℝ)+2)^2 else (1:ℝ)) :=
    le_ciInf hP
  have hB : (1:ℝ) ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2) := by
    have hfac : ∀ p ∈ N.primeFactors.filter (fun p => 2 < p), (1:ℝ) ≤ ((p:ℝ)-1)/((p:ℝ)-2) := by
      intro p hp
      have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
      have hp3 : (3:ℝ) ≤ (p:ℝ) := by
        have h3 : 3 ≤ p := hp2
        exact_mod_cast h3
      rw [le_div_iff₀ (by linarith)]
      linarith
    calc (1:ℝ) = ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (1:ℝ) := by simp
      _ ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2) :=
          Finset.prod_le_prod₀ (fun p _ => by norm_num) hfac
  nlinarith [hA, hB]
