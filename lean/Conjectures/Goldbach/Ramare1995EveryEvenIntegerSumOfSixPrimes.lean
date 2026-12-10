import Mathlib
import Conjectures.Goldbach.R32S0LeFour

theorem Conjectures.Goldbach.Ramare1995EveryEvenIntegerSumOfSixPrimes : (letI := Classical.propDecidable;
∀ n : ℕ, 4 ≤ n → n % 2 = 0 →
  ∃ k : ℕ, 2 ≤ k ∧ k ≤ 6 ∧
    ∃ ps : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (ps i)) ∧
      Finset.sum Finset.univ ps = n) := by
  intro n hn _
  obtain ⟨l,hlen,hp,hs⟩ := Conjectures.Goldbach.R32S0LeFour (n-2) (by omega)
  let s := l.filter (· ≠ 0)
  have remove_zero (t : List ℕ) : (t.filter (· ≠ 0)).sum = t.sum := by
    induction t with
    | nil => simp
    | cons a t ih => by_cases ha : a = 0 <;> simp [ha] <;> simpa using ih
  have hsum : s.sum = n-2 := (remove_zero l).trans hs
  have hne : s ≠ [] := by
    intro he
    rw [he] at hsum
    simp at hsum
    omega
  have hlen' := List.length_filter_le (fun p : ℕ => decide (p ≠ 0)) l
  have hpos := List.length_pos_iff.mpr hne
  let t := 2 :: s
  refine ⟨t.length, ?_, ?_, t.get, ?_, ?_⟩
  · simp [t]; omega
  · change s.length + 1 ≤ 6
    change s.length ≤ l.length at hlen'
    omega
  · intro i
    have hi := List.get_mem t i
    rcases List.mem_cons.mp hi with h | h
    · rw [h]; decide
    · have hmem := List.mem_filter.mp h
      exact (hp _ hmem.1).resolve_left (by simpa using hmem.2)
  · rw [← List.sum_ofFn, List.ofFn_get]
    change 2+s.sum = n
    omega
