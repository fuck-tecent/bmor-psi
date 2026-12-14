import Mathlib

theorem Conjectures.Goldbach.Ogp11Even : (by
  classical
  exact
    let N := fun (A : ℕ → Prop) (S : Finset ℕ) => ((S.filter A).card : ℝ)
    let p := fun A (S : Finset ℕ) => N A S / S.card
    let ok := fun A (P C D : Finset ℕ) =>
      Disjoint P C ∧ C.Nonempty ∧ D.Nonempty ∧ ∃ L U : ℝ, L ≤ N A (P ∪ C) ∧ N A D ≤ U ∧
        |p A C - p A D| < L/C.card - U/D.card
    ∀ C D : Finset ℕ, C.Nonempty → D.Nonempty →
    let A := fun n : ℕ => Even n.primeFactorsList.length
    let L := fun S : Finset ℕ => (∑ n ∈ S, (-1 : ℝ)^n.primeFactorsList.length)/S.card
    |p A C-p A D| = |L C-L D|/2) := by
  classical
  dsimp only
  intro C D hC hD
  have key : ∀ S : Finset ℕ, S.Nonempty → (∑ n ∈ S, (-1 : ℝ)^n.primeFactorsList.length)/S.card = 2 * (((S.filter (fun n => Even n.primeFactorsList.length)).card : ℝ) / S.card) - 1 := by
    intro S hS
    have hpos : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
    have hs : ∑ n ∈ S, (-1 : ℝ)^n.primeFactorsList.length = 2 * ((S.filter (fun n => Even n.primeFactorsList.length)).card : ℝ) - S.card := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun n => Even n.primeFactorsList.length)]
      have e1 : ∑ n ∈ S.filter (fun n => Even n.primeFactorsList.length), (-1:ℝ)^n.primeFactorsList.length = ∑ n ∈ S.filter (fun n => Even n.primeFactorsList.length), (1:ℝ) :=
        Finset.sum_congr rfl (fun n hn => (Finset.mem_filter.1 hn).2.neg_one_pow)
      have e2 : ∑ n ∈ S.filter (fun n => ¬ Even n.primeFactorsList.length), (-1:ℝ)^n.primeFactorsList.length = ∑ n ∈ S.filter (fun n => ¬ Even n.primeFactorsList.length), (-1:ℝ) :=
        Finset.sum_congr rfl (fun n hn => (Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hn).2).neg_one_pow)
      rw [e1, e2]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
      have h0 := Finset.card_filter_add_card_filter_not (s := S) (fun n => Even n.primeFactorsList.length)
      have h00 : ((S.filter (fun n => Even n.primeFactorsList.length)).card : ℝ) + ((S.filter (fun n => ¬ Even n.primeFactorsList.length)).card : ℝ) = S.card := by exact_mod_cast h0
      linarith
    rw [hs]
    field_simp
  rw [key C hC, key D hD]
  rw [show ∀ a b : ℝ, 2 * a - 1 - (2 * b - 1) = 2 * (a - b) from fun a b => by ring, abs_mul]
  norm_num <;> convert rfl
