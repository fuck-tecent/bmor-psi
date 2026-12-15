import Mathlib
import Conjectures.LogRank.McgDepth
import Conjectures.LogRank.McgSimulate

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

theorem Conjectures.LogRank.McgBridge : (by
  classical
  exact
    (∃ K d : ℕ, 0 < K ∧ 0 < d ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    ∃ (k : ℕ) (a : Finset (Fin k) → ℝ) (X : Fin m → Finset (Fin k)) (Y : Fin n → Finset (Fin k)),
    let f := fun X : Finset (Fin k) => ∑ S ∈ X.powerset, a S
    let s := (Finset.univ.filter (fun S : Finset (Fin k) => S ≠ ∅ ∧ a S ≠ 0)).card
    (∀ T, f T = 0 ∨ f T = 1) ∧ (∀ i j, M i j = f (X i ∩ Y j)) ∧
    1+Nat.log 2 s ≤ K*(1+Nat.log 2 M.rank)^d)
    → (by
      classical
      exact
        ∃ C d : ℕ, 0 < C ∧ 0 < d ∧
        ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
        ∃ (owner : ℕ → Bool) (row : ℕ → Fin m → Bool) (col : ℕ → Fin n → Bool) (out : ℕ → ℝ),
        ∀ i j, let step := fun v : ℕ => 2*v + (if (if owner v then row v i else col v j) then 1 else 0)
        M i j = out ((step^[C*(1+Nat.log 2 M.rank)^d]) 1))) := by
  classical
  rintro ⟨K,d,kp,dp,extend⟩
  obtain ⟨C,hC,depth⟩ := Conjectures.LogRank.McgDepth
  refine ⟨2*C*K^7,d*7,by positivity,by positivity,?_⟩
  intro m n M hm hn hM
  obtain ⟨k,a,X,Y,bool,rep,limit⟩ := extend m n M hm hn hM
  obtain ⟨b,le,tree⟩ := depth k a bool
  obtain ⟨owner,row,col,out,corr⟩ := Conjectures.LogRank.McgSimulate k a b tree
  let target := 2*C*K^7*(1+Nat.log 2 M.rank)^(d*7)
  have fit : 2*b ≤ target := by
    unfold target
    rw [mul_assoc (2*C),pow_mul,← mul_pow,mul_assoc]
    exact Nat.mul_le_mul_left 2 (le.trans
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_left limit _)))
  refine ⟨owner,fun v i => row v (X i),fun v j => col v (Y j),
    fun v => out ((fun u : ℕ => u/2)^[target-2*b] v),?_⟩
  intro i j step
  have pop (v) : step v / 2 = v := by unfold step; split_ifs <;> omega
  exact (rep i j).trans ((corr (X i) (Y j)).trans (congrArg out (discardExtra step pop fit).symm))
