import Mathlib

theorem Conjectures.Cuts.Refutedf1cdaeda70ce1eb644148a7 : ¬ (letI := Classical.propDecidable;
∀ N z : ℕ, 2 ≤ z → 1 ≤ N →
  ∀ lam : ℕ → ℝ, lam 1 = 1 → (∀ d : ℕ, z < d → lam d = 0) →
    (((Finset.Icc 1 N).filter (fun n : ℕ =>
      ∀ p : ℕ, Nat.Prime p → p < z → ¬(p ∣ n))).card : ℝ) ≤
      Finset.sum (Finset.Icc 1 N) (fun n : ℕ =>
        (Finset.sum ((Nat.divisors n).filter (fun d : ℕ => d ≤ z)) lam) ^ 2)) := by
  classical
  intro hall
  let lam := fun d : ℕ => if d=1 then (1:ℝ) else if d=2 then -1 else 0
  have h := hall 2 2 (by decide) (by decide) lam (by simp [lam]) (by
    intro d hd
    simp [lam,show d≠1 by omega,show d≠2 by omega])
  have hprime (n : ℕ) : ∀ p : ℕ, p.Prime → p<2 → ¬p ∣ n := by
    intro p hp hlt
    exact False.elim ((not_lt_of_ge hp.two_le) hlt)
  have hI : Finset.Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  have hfull : ((Finset.Icc 1 2).filter (fun n : ℕ =>
      ∀ p : ℕ, p.Prime → p<2 → ¬p ∣ n)) = Finset.Icc 1 2 :=
    Finset.filter_true_of_mem (fun n _ => hprime n)
  rw [hfull,hI] at h
  simp only [Finset.sum_insert (show (1:ℕ) ∉ ({2} : Finset ℕ) by decide),
    Finset.sum_singleton] at h
  let good := fun n : ℕ => n.divisors.filter (fun d => d ≤ 2)
  have hg₁ : good 1 = {1} := by dsimp [good]; decide
  have hg₂ : good 2 = {1,2} := by dsimp [good]; decide
  have hf (n : ℕ) (D : DecidablePred (fun d : ℕ => d ≤ 2)) :
      @Finset.filter ℕ (fun d : ℕ => d ≤ 2) D n.divisors =
        good n := by ext d; simp only [good,Finset.mem_filter]
  have h₁ (D : DecidablePred (fun d : ℕ => d ≤ 2)) :
      @Finset.filter ℕ (fun d : ℕ => d ≤ 2) D (Nat.divisors 1) = {1} :=
    (hf 1 D).trans hg₁
  have h₂ (D : DecidablePred (fun d : ℕ => d ≤ 2)) :
      @Finset.filter ℕ (fun d : ℕ => d ≤ 2) D (Nat.divisors 2) = {1,2} :=
    (hf 2 D).trans hg₂
  rw [h₁,h₂] at h
  norm_num [lam] at h
