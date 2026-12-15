import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.Wave15Pairs : (by
  classical
  exact
    let zeros := fun (T : ℝ) (S : Finset ℂ) => ∀ r : ℂ,
     (r ∈ S ↔ 0 < r.re ∧ r.re < 1 ∧ |r.im| ≤ T ∧ riemannZeta r = 0)
    let W := fun (S : Finset ℂ) (x : ℝ) =>
     x - (∑ r ∈ S, (analyticOrderNatAt riemannZeta r : ℂ)*(x : ℂ)^r/r).re -
     Real.log (2*Real.pi) - Real.log (1-1/x^2)/2
    let J := fun (S : Finset ℂ) (n : ℕ) => W S (n+1/2) - W S ((n : ℝ)-1/2)
    let L := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let C := fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, L n
    let clean := fun n : ℕ => ¬ ∃ a k : ℕ, 2 ≤ a ∧ 2 ≤ k ∧ n = a^k
    let hit := fun (S : Finset ℂ) (n : ℕ) => 2 ≤ n ∧ clean n ∧ 1/3 < J S n
    let pairs := fun (S : Finset ℂ) (N : ℕ) =>
     ((Finset.range N).filter (fun n => hit S n ∧ hit S (N-n))).card
    ∀ (S : Finset ℂ) (N : ℕ), 4 ≤ N →
     (∀ n : ℕ, 2 ≤ n → n ≤ N → |J S n - L n| ≤ 1/8) →
     pairs S N = ((Finset.range N).filter (fun n => n.Prime ∧ (N-n).Prime)).card) := by
  classical
  intro zeros W J L C clean hit pairs S N hN herr
  have decode (n : ℕ) (hn : n ≤ N) : hit S n ↔ n.Prime := by
    constructor
    · rintro ⟨h2,hc,hj⟩
      have hpos : 0 < ArithmeticFunction.vonMangoldt n := by
        have h := (abs_le.mp (herr n h2 hn)).2
        change J S n - ArithmeticFunction.vonMangoldt n ≤ 1/8 at h
        linarith
      obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_pos_iff.mp hpos)
      by_cases h1 : k = 1
      · rw [h1,pow_one] at he
        exact he ▸ hp
      exact (hc ⟨p,k,hp.two_le,by omega,he.symm⟩).elim
    · intro h
      refine ⟨h.two_le, ?_, ?_⟩
      · rintro ⟨a,k,_,hk,he⟩
        rw [he] at h
        exact Nat.Prime.not_prime_pow hk h
      have hh := (abs_le.mp (herr n h.two_le hn)).1
      change -(1/8 : ℝ) ≤ J S n - ArithmeticFunction.vonMangoldt n at hh
      rw [ArithmeticFunction.vonMangoldt_apply_prime h] at hh
      have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ n by exact_mod_cast h.two_le)
      linarith [Real.log_two_gt_d9]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro n hn
  exact and_congr (decode n (Finset.mem_range.mp hn).le) (decode (N-n) (Nat.sub_le _ _))
