import Conjectures.Erdos.P1057.Part081

theorem Erdos1057Adapter.historical_iff_nat (n : ℕ) :
    IsCarmichael n ↔ Nat.IsCarmichael n := by
  constructor
  · intro h
    have hbasic := h 1 (by omega) (Nat.coprime_one_right n)
    have hn : 1 < n := hbasic.2.2
    have hn2 : n ≠ 2 := by
      intro hn
      subst n
      exact hbasic.2.1 Nat.prime_two
    refine ⟨by omega, hbasic.2.1, ?_⟩
    intro b hb
    by_cases hbpos : 1 ≤ b
    · exact (h b hbpos hb.symm).1
    · have hb0 : b = 0 := by omega
      subst b
      have hn1 : n = 1 := by simpa using hb.symm
      omega
  · rintro ⟨hn, hnp, hprob⟩ b hb hcop
    exact ⟨hprob b hcop.symm, hnp, by omega⟩


theorem Erdos1057Adapter.counting_eq (x : ℝ) :
    Erdos1057.carmichaelCounting x =
    ({n : ℕ | Nat.IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard : ℝ) := by
  unfold Erdos1057.carmichaelCounting
  congr 2
  ext n
  exact and_congr_left fun _ => Erdos1057Adapter.historical_iff_nat n

namespace Conjectures.Erdos
abbrev IsCarmichael := Nat.IsCarmichael

theorem P1057 : (letI := Classical.propDecidable;
open Nat Real Filter Set in
open scoped Topology Asymptotics in
let carmichaelCounting (x : ℝ) : ℝ :=
  ({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard : ℝ);
Tendsto (fun x ↦ Real.log (carmichaelCounting x) / Real.log x) atTop (𝓝 1)) := by
  simpa only [IsCarmichael, Erdos1057Adapter.counting_eq] using Bounty.target.mp True.intro
end Conjectures.Erdos
