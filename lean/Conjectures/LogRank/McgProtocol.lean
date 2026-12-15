import Mathlib
import Conjectures.LogRank.McgDepth
import Conjectures.LogRank.McgSimulate
import Conjectures.LogRank.McgRank

-- Additional transcript bits need not be fixed in advance.
-- Erasing the last bit is a left inverse of every protocol step.
private theorem discardExtra (step : ℕ → ℕ) (pop : ∀ v, step v / 2 = v)
    {short long : ℕ} (le : short ≤ long) :
    (fun v : ℕ => v / 2)^[long-short] (step^[long] 1) = step^[short] 1 := by
  have drop (k v : ℕ) : (fun u : ℕ => u / 2)^[k] (step^[k] v) = v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' step,Function.iterate_succ_apply]
      exact (congrArg (fun w => (fun u : ℕ => u/2)^[k] w) (pop _)).trans ih
  have e : step^[long] 1 = step^[long-short] (step^[short] 1) := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel le]
  rw [e,drop]

theorem Conjectures.LogRank.McgProtocol : (by
  classical
  exact
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (a : Finset (Fin n) → ℝ),
    let f := fun X : Finset (Fin n) => ∑ S ∈ X.powerset, a S
    let M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ := Matrix.of (fun X Y => f (X ∩ Y))
    (∀ X, f X = 0 ∨ f X = 1) →
    ∃ (owner : ℕ → Bool) (row : ℕ → (Finset (Fin n)) → Bool) (col : ℕ → (Finset (Fin n)) → Bool) (out : ℕ → ℝ),
    ∀ i j, let step := fun v : ℕ => 2*v + (if (if owner v then row v i else col v j) then 1 else 0)
    M i j = out ((step^[C*(1+Nat.log 2 M.rank)^7]) 1)) := by
  classical
  obtain ⟨C,hC,depth⟩ := Conjectures.LogRank.McgDepth
  refine ⟨2*C, by positivity, ?_⟩
  intro n a f M bool
  obtain ⟨b,le,tree⟩ := depth n a bool
  obtain ⟨owner,row,col,out,corr⟩ := Conjectures.LogRank.McgSimulate n a b tree
  let d := 2*C*(1+Nat.log 2 M.rank)^7
  have rank : (Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ a S ≠ 0)).card ≤ M.rank := by
    rw [show M.rank = _ from Conjectures.LogRank.McgRank n a]
    exact Finset.card_le_card fun S hs => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hs).2.2⟩
  have fit : 2*b ≤ d := by
    unfold d
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    exact le.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
      (Nat.add_le_add_left (Nat.log_mono_right rank) 1) 7))
  refine ⟨owner,row,col,fun v => out ((fun u : ℕ => u/2)^[d-2*b] v),?_⟩
  intro i j step
  have pop (v) : step v / 2 = v := by unfold step; split_ifs <;> omega
  exact (corr i j).trans (congrArg out (discardExtra step pop fit).symm)
