import Mathlib

namespace Conjectures.LogRank.McgSimulateAux

def simDecode (w : ℕ) : ℕ :=
  if w ≤ 1 then 1
  else 2 * simDecode (w / 4) + (if w % 4 = 3 then 1 else 0)
termination_by w
decreasing_by
  omega

def isEvenDepth (w : ℕ) : Bool :=
  if w ≤ 1 then true
  else !(isEvenDepth (w / 2))
termination_by w
decreasing_by
  omega

lemma isEvenDepth_step {w c : ℕ} (hw : 1 ≤ w) (hc : c ≤ 1) :
    isEvenDepth (2 * w + c) = !(isEvenDepth w) := by
  have hgt : ¬ (2 * w + c ≤ 1) := by omega
  have hdiv : (2 * w + c) / 2 = w := by omega
  conv_lhs => rw [isEvenDepth]
  simp [hgt, hdiv]

lemma simDecode_step2 {w d : ℕ} (hw : 1 ≤ w) (hd : d ≤ 3) :
    simDecode (4 * w + d) = 2 * simDecode w + (if d = 3 then 1 else 0) := by
  have hgt : ¬ (4 * w + d ≤ 1) := by omega
  have hdiv : (4 * w + d) / 4 = w := by omega
  have hmod : (4 * w + d) % 4 = d := by omega
  conv_lhs => rw [simDecode]
  simp [hgt, hdiv, hmod]

end Conjectures.LogRank.McgSimulateAux

theorem Conjectures.LogRank.McgSimulate : (by
  classical
  exact
    ∀ (n : ℕ) (a : Finset (Fin n) → ℝ),
    let f := fun X : Finset (Fin n) => ∑ S ∈ X.powerset, a S
    ∀ b : ℕ, (∃ (query : ℕ → Finset (Fin n)) (out : ℕ → ℝ), ∀ X : Finset (Fin n),
    let step := fun v : ℕ => 2*v + (if query v ⊆ X then 1 else 0)
    f X = out ((step^[b]) 1)) →
    ∃ (owner : ℕ → Bool) (row : ℕ → (Finset (Fin n)) → Bool) (col : ℕ → (Finset (Fin n)) → Bool) (out : ℕ → ℝ),
    ∀ i j, let step := fun v : ℕ => 2*v + (if (if owner v then row v i else col v j) then 1 else 0)
    f (i ∩ j) = out ((step^[2*b]) 1)) := by
  classical
  intro n a f b ⟨query, out, hcomp⟩
  let owner : ℕ → Bool := Conjectures.LogRank.McgSimulateAux.isEvenDepth
  let row : ℕ → Finset (Fin n) → Bool := fun w X =>
    decide (query (Conjectures.LogRank.McgSimulateAux.simDecode w) ⊆ X)
  let col : ℕ → Finset (Fin n) → Bool := fun w X =>
    decide (query (Conjectures.LogRank.McgSimulateAux.simDecode (w / 2)) ⊆ X)
  let out' : ℕ → ℝ := fun w => out (Conjectures.LogRank.McgSimulateAux.simDecode w)
  refine ⟨owner, row, col, out', fun i j => ?_⟩
  let step1 : ℕ → ℕ := fun v => 2 * v + (if query v ⊆ i ∩ j then 1 else 0)
  let step2 : ℕ → ℕ := fun v => 2 * v + (if (if owner v then row v i else col v j) then 1 else 0)
  have hinv : ∀ k : ℕ,
      1 ≤ (step2^[2 * k]) 1 ∧
      Conjectures.LogRank.McgSimulateAux.isEvenDepth ((step2^[2 * k]) 1) = true ∧
      Conjectures.LogRank.McgSimulateAux.simDecode ((step2^[2 * k]) 1) = (step1^[k]) 1 := by
    intro k
    induction k with
    | zero =>
      simp [Conjectures.LogRank.McgSimulateAux.isEvenDepth,
        Conjectures.LogRank.McgSimulateAux.simDecode]
    | succ k ih =>
      rcases ih with ⟨hw_ge, hw_even, hw_dec⟩
      set w := (step2^[2 * k]) 1
      have hiter2 : (step2^[2 * (k + 1)]) 1 = step2 (step2 w) := by
        rw [Nat.mul_succ, add_comm (2 * k) 2, Function.iterate_add_apply]
        rfl
      have hiter1 : (step1^[k + 1]) 1 = step1 ((step1^[k]) 1) :=
        Function.iterate_succ_apply' step1 k 1
      rw [hiter2, hiter1, ← hw_dec]
      have hstep_w : step2 w = 2 * w + (if query (Conjectures.LogRank.McgSimulateAux.simDecode w) ⊆ i then 1 else 0) := by
        simp [step2, owner, row, hw_even]
      set r := if query (Conjectures.LogRank.McgSimulateAux.simDecode w) ⊆ i then 1 else 0
      have hr_le : r ≤ 1 := by dsimp [r]; split_ifs <;> omega
      have hw1_ge : 1 ≤ step2 w := by rw [hstep_w]; omega
      have hw1_even : Conjectures.LogRank.McgSimulateAux.isEvenDepth (step2 w) = false := by
        rw [hstep_w, Conjectures.LogRank.McgSimulateAux.isEvenDepth_step hw_ge hr_le, hw_even]
        rfl
      have hw1_div : (step2 w) / 2 = w := by rw [hstep_w]; omega
      have hstep_false : ∀ v : ℕ, owner v = false →
          step2 v = 2 * v + (if query (Conjectures.LogRank.McgSimulateAux.simDecode (v / 2)) ⊆ j then 1 else 0) := by
        intro v hv
        simp [step2, hv, col]
      have hstep_w1 : step2 (step2 w) = 2 * (step2 w) +
          (if query (Conjectures.LogRank.McgSimulateAux.simDecode w) ⊆ j then 1 else 0) := by
        rw [hstep_false (step2 w) hw1_even, hw1_div]
      set c := if query (Conjectures.LogRank.McgSimulateAux.simDecode w) ⊆ j then 1 else 0
      have hc_le : c ≤ 1 := by dsimp [c]; split_ifs <;> omega
      have hw2_ge : 1 ≤ step2 (step2 w) := by rw [hstep_w1]; omega
      have hw2_even : Conjectures.LogRank.McgSimulateAux.isEvenDepth (step2 (step2 w)) = true := by
        rw [hstep_w1, Conjectures.LogRank.McgSimulateAux.isEvenDepth_step hw1_ge hc_le, hw1_even]
        rfl
      have hw2_eq : step2 (step2 w) = 4 * w + (2 * r + c) := by
        rw [hstep_w1, hstep_w]; ring
      have hd_le : 2 * r + c ≤ 3 := by omega
      have hw2_dec : Conjectures.LogRank.McgSimulateAux.simDecode (step2 (step2 w)) =
          step1 (Conjectures.LogRank.McgSimulateAux.simDecode w) := by
        rw [hw2_eq, Conjectures.LogRank.McgSimulateAux.simDecode_step2 hw_ge hd_le]
        dsimp [step1]
        have hsub : (if 2 * r + c = 3 then 1 else 0) =
            (if query (Conjectures.LogRank.McgSimulateAux.simDecode w) ⊆ i ∩ j then 1 else 0) := by
          dsimp [r, c]
          by_cases hi : query (Conjectures.LogRank.McgSimulateAux.simDecode w) ⊆ i <;>
            by_cases hj : query (Conjectures.LogRank.McgSimulateAux.simDecode w) ⊆ j <;>
            simp [hi, hj, Finset.subset_inter_iff]
        rw [hsub]
      exact ⟨hw2_ge, hw2_even, hw2_dec⟩
  change f (i ∩ j) = out' ((step2^[2 * b]) 1)
  dsimp [out']
  rw [(hinv b).2.2]
  exact hcomp (i ∩ j)
