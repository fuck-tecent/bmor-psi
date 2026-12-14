import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

open scoped Classical

private theorem sieveLength {n z : ℕ} (hn : 1 < n) (hsmall : n < z^3) (hrough : z < n.minFac) :
    ¬ n.Prime ↔ n.primeFactorsList.length = 2 := by
  have hlen : 0 < n.primeFactorsList.length :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hn
  have hone : n.primeFactorsList.length = 1 ↔ n.Prime :=
    ArithmeticFunction.cardFactors_eq_one_iff_prime
  have hfac : n.minFac ^ n.primeFactorsList.length ≤ n := by
    simpa only [Nat.prod_primeFactorsList (by omega : n ≠ 0)] using
      List.pow_length_le_prod n.primeFactorsList n.minFac (fun p hp =>
        Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
          (Nat.dvd_of_mem_primeFactorsList hp))
  have hbound : n.primeFactorsList.length < 3 := by
    by_contra! h
    have hmin := Nat.pow_le_pow_left hrough.le 3
    have hpow := Nat.pow_le_pow_right (Nat.minFac_pos n) h
    omega
  rw [← hone]
  omega

private theorem sieveCount {α : Type*} (S : Finset α) (L R : α → Prop)
    [DecidablePred L] [DecidablePred R] :
    ((S.filter L).card : ℤ) + ((S.filter R).card : ℤ) - (S.card : ℤ) =
      ((S.filter (fun a => L a ∧ R a)).card : ℤ) -
        ((S.filter (fun a => ¬ L a ∧ ¬ R a)).card : ℤ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    by_cases hL : L a <;> by_cases hR : R a <;>
      simp [Finset.filter_insert, ha, hL, hR] at * <;> omega

theorem Conjectures.TwinPrimes.DeepSieveSignedMargin : (by
  classical
  exact
    ∀ X z z' : ℕ, 2≤z → z≤z' → X+2<z^3 → 2*z'<X →
      let I := Finset.Ioc (X/2) X
      let good := fun (z : ℕ) => I.filter (fun n => z < n.minFac ∧ z < (n+2).minFac)
      let m := fun u => (((good u).filter Nat.Prime).card : ℤ) +
        (((good u).filter (fun n => (n+2).Prime)).card : ℤ) - ((good u).card : ℤ)
      let c := fun u => ((good u).filter (fun n => n.primeFactorsList.length=2 ∧ (n+2).primeFactorsList.length=2)).card
      let t := (I.filter (fun n => n.Prime ∧ (n+2).Prime)).card
      (m z = (t : ℤ) - (c z : ℤ)) ∧ (m z' = (t : ℤ) - (c z' : ℤ)) ∧ m z ≤ m z') := by
  classical
  intro X z w hz hzw hcube hX I good m c t
  have hpos (n : ℕ) (hn : n ∈ I) : w < n ∧ 1 < n ∧ n+2 < z^3 := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
    omega
  have layer (u : ℕ) (hzu : z ≤ u) (huw : u ≤ w) : m u = (t : ℤ) - (c u : ℤ) := by
    have hprime : (good u).filter (fun n : ℕ => n.Prime ∧ (n+2).Prime) =
        I.filter (fun n : ℕ => n.Prime ∧ (n+2).Prime) := by
      ext n
      simp only [good, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hn,_⟩,hp⟩; exact ⟨hn,hp⟩
      · rintro ⟨hn,hp⟩
        refine ⟨⟨hn, ?_⟩,hp⟩
        rw [hp.1.minFac_eq, hp.2.minFac_eq]
        have h := hpos n hn
        omega
    have hcomp : (good u).filter (fun n : ℕ => ¬n.Prime ∧ ¬(n+2).Prime) =
        (good u).filter (fun n : ℕ => n.primeFactorsList.length = 2 ∧ (n+2).primeFactorsList.length = 2) := by
      ext n
      simp only [Finset.mem_filter]
      apply and_congr_right
      intro hn
      obtain ⟨hi,hf,hf'⟩ := Finset.mem_filter.mp hn
      obtain ⟨_,h1,h2⟩ := hpos n hi
      exact and_congr (sieveLength h1 (by omega : n < z^3) (lt_of_le_of_lt hzu hf))
        (sieveLength (by omega : 1 < n+2) h2 (lt_of_le_of_lt hzu hf'))
    dsimp only [m, t, c]
    rw [← hprime, ← hcomp]
    exact sieveCount (good u) Nat.Prime (fun n : ℕ => (n+2).Prime)
  have hcard : c w ≤ c z := by
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hg,hlen⟩ := Finset.mem_filter.mp hn
    obtain ⟨hi,hf,hf'⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi, lt_of_le_of_lt hzw hf, lt_of_le_of_lt hzw hf'⟩, hlen⟩
  have hzEq := layer z le_rfl hzw
  have hwEq := layer w hzw le_rfl
  refine ⟨hzEq, hwEq, ?_⟩
  rw [hzEq, hwEq]
  exact sub_le_sub_left (by exact_mod_cast hcard) _
