import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

private theorem witness_union_bound (A : ℕ → Finset ℕ) (I : Finset ℕ) :
    (∑ b ∈ I, (A b).card) ≤ (I.biUnion A).card +
      ∑ b ∈ I, ∑ c ∈ I.filter (fun j => b < j), (A b ∩ A c).card := by
  induction I using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have hnot : a ∉ s := fun h => (Nat.lt_irrefl a) (ha a h)
    have hfirst : (insert a s).filter (fun j => a < j) = s := by
      rw [Finset.filter_insert, if_neg (Nat.lt_irrefl a)]
      exact Finset.filter_eq_self.mpr ha
    have hrest :
        (∑ b ∈ s, ∑ c ∈ (insert a s).filter (fun j => b < j), (A b ∩ A c).card) =
          ∑ b ∈ s, ∑ c ∈ s.filter (fun j => b < j), (A b ∩ A c).card := by
      refine Finset.sum_congr rfl (fun b hb => ?_)
      rw [Finset.filter_insert, if_neg (Nat.not_lt_of_ge (ha b hb).le)]
    have hov : (A a ∩ s.biUnion A).card ≤ ∑ c ∈ s, (A a ∩ A c).card := by
      rw [Finset.inter_biUnion]
      exact Finset.card_biUnion_le
    have hcard := Finset.card_union_add_card_inter (A a) (s.biUnion A)
    rw [Finset.sum_insert hnot, Finset.biUnion_insert, Finset.sum_insert hnot, hfirst, hrest]
    omega

theorem Conjectures.Goldbach.Gs09WitnessSieve : (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    let W := fun r k a : ℕ => 0<Q r a ∧ k*Q r a<r ∧ 4*(r-Q r (a+1))<r
    let S := fun r k : ℕ => (Finset.Ico 2 k).filter (fun a => W r k a)
    ∀ k n : ℕ, 2≤k →
      let P := (Finset.Ico 1 n).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p) ∧ p<n-p)
      let A := fun b : ℕ => P.filter (fun p => b∈S p k ∧ b∈S (n-p) k)
      let I := Finset.Ico 2 k
      ∀ t : ℕ, t+(∑ b∈I, ∑ c∈I.filter (fun j => b<j), (A b ∩ A c).card)<∑ b∈I,(A b).card →
      t<(I.biUnion A).card) := by
  intro Q W S k n _hk P A I t h
  exact Nat.lt_of_add_lt_add_right (lt_of_lt_of_le h (witness_union_bound A I))
