import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Complete

/-
Erdos problem 672: the product of k >= 4 terms of an arithmetic progression of positive
integers with coprime first term and difference is never a perfect power, so the frozen
existence statement is false. The proof `Next672.erdos_672` is adapted from
helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e; the auxiliary files
carry the source and license headers. This file only matches the frozen statement.
-/

theorem Conjectures.Cuts.Refutece6c10cd5119a355866d983a : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
∃ n d k q l : ℕ, 0 < n ∧ 0 < d ∧ n.Coprime d ∧ 4 ≤ k ∧ 2 ≤ l ∧
  (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l
)) := by
  rintro ⟨n, d, k, q, l, hn, hd, hc, hk, hl, he⟩
  exact Next672.erdos_672 hn hd hc hk hl q he
