import Conjectures.LonelyRunner.TenOpenFaceCompression.Defs

namespace TFace
open Finset

/-- Adapted from the budget bisection in LargePeriodBinaryWitness,
    with positive interval sums replacing cumulative cost differences. -/
theorem findSeek (h : ℕ) (f : ℕ → ℤ) (hh : 0 < h) (hf : 0 < ∑ x ∈ Finset.range h, f x) :
    ∃ z < h, seek h f z ∧ 0 < f z := by
  let prepend (a : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
    Nat.casesOn (motive := fun _ => ℕ) j a f
  have go : ∀ (n l u : ℕ), u - l = n → l < u → u ≤ h →
      0 < ∑ x ∈ Ico l u, f x →
      ∃ (depth : ℕ) (lo hi : ℕ → ℕ),
        lo 0 = l ∧ hi 0 = u ∧ 2 ^ depth < 2 * n ∧
        (∀ j ≤ depth, lo j < hi j ∧ hi j ≤ h ∧
          0 < ∑ x ∈ Ico (lo j) (hi j), f x) ∧
        (∀ j < depth,
          let mid := (lo j + hi j) / 2
          ((lo (j+1) = lo j ∧ hi (j+1) = mid) ∨
            (lo (j+1) = mid ∧ hi (j+1) = hi j))) ∧
        hi depth = lo depth + 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l u hlen hlu huh hbudget
      by_cases hone : u = l + 1
      · refine ⟨0, fun _ => l, fun _ => u, rfl, rfl, ?_, ?_, ?_, hone⟩
        · rw [pow_zero]
          omega
        · exact fun _ _ => ⟨hlu, huh, hbudget⟩
        · intro j hj
          omega
      let m := (l + u) / 2
      obtain ⟨a, b, hside, hcost⟩ :
          ∃ a b : ℕ, ((a = l ∧ b = m) ∨ (a = m ∧ b = u)) ∧
            0 < ∑ x ∈ Ico a b, f x := by
        by_cases hleft : 0 < ∑ x ∈ Ico l m, f x
        · exact ⟨l, m, Or.inl ⟨rfl, rfl⟩, hleft⟩
        · have hm : l ≤ m := by unfold m; omega
          have hn : m ≤ u := by unfold m; omega
          rw [← sum_Ico_consecutive f hm hn] at hbudget
          exact ⟨m, u, Or.inr ⟨rfl, rfl⟩, by omega⟩
      have hs : a < b ∧ b ≤ h ∧ b - a < n ∧ 2 * (b - a) ≤ n + 1 := by
        rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [m] <;> omega
      obtain ⟨d, lo, hi, hlo, hhi, hpow, hvalid, hstep, hend⟩ :=
        ih (b - a) hs.2.2.1 a b rfl hs.1 hs.2.1 hcost
      refine ⟨d + 1, prepend l lo, prepend u hi, rfl, rfl, ?_, ?_, ?_, hend⟩
      · have hlt : 2 ^ d < n := by
          cases d with
          | zero =>
            rw [pow_zero]
            omega
          | succ k =>
            rw [pow_succ] at hpow ⊢
            omega
        rw [pow_succ]
        omega
      · intro j hj
        cases j with
        | zero => exact ⟨hlu, huh, hbudget⟩
        | succ k => exact hvalid k (Nat.le_of_succ_le_succ hj)
      · intro j hj
        cases j with
        | zero =>
          change (lo 0 = l ∧ hi 0 = m) ∨ (lo 0 = m ∧ hi 0 = u)
          rw [hlo, hhi]
          exact hside
        | succ k => exact hstep k (Nat.lt_of_succ_lt_succ hj)
  rw [range_eq_Ico] at hf
  obtain ⟨m,lo,hi,hlo,hhi,hpow,hvalid,hstep,hend⟩ := go h 0 h (Nat.sub_zero h) hh le_rfl hf
  obtain ⟨hl,hu,hf'⟩ := hvalid m le_rfl
  refine ⟨lo m, hl.trans_le hu, ⟨m,lo,hi,hlo,hhi,hpow,?_,hstep,rfl,hend⟩, ?_⟩
  · intro i hi'
    exact ⟨(hvalid i hi').1, (hvalid i hi').2.2⟩
  · rwa [hend, Nat.Ico_succ_singleton, sum_singleton] at hf'

end TFace
